//! 对 g4_pairs 的前 N 组 (R,S)（同序），把 D 写成素因子乘积 p1^a1 * p2^a2 * ...
//!   模式 d1：D = 2^S − 3^R（默认）；模式 d3：D = 3^S − 2^R。
//!   （D2 = −D1、D4 = −D3，分解相同。）
//!
//! 步骤：
//! 1. 对每个素数 5 ≤ p ≤ 10^7，用剩余表找出所有满足 p | D 的组：
//!    d1：把 2^S mod p（S = 1..S_max，若 ord_p(2) ≤ S_max 则记周期）放进哈希表，
//!        对 R = 1..R_max 查 3^R mod p；d3 把 2、3 互换。
//! 2. 对每组构造 D 的大整数，依次除尽这些 p，得到指数和余因子 C。
//! 3. 余因子：C = 1 → 完全分解；C < 10^14 → C 是素数（它没有 ≤ 10^7 的因子）；
//!    C < 2^127 → Miller–Rabin + Pollard–Brent rho 继续分解；
//!    否则记为 "C<位数>"（未分解，也未判断素性）。
//!
//! 用法：dfactor [N=1000000] [d1|d3] [输出文件=D1_factor.csv / D3_factor.csv]

use std::fs::File;
use std::io::{BufWriter, Write};
use std::thread;

const PMAX: usize = 10_000_000;

// ---------------- 大整数（u32 limbs，小端） ----------------

fn mul_small(a: &mut Vec<u32>, m: u32) {
    let mut carry: u64 = 0;
    for limb in a.iter_mut() {
        let t = (*limb as u64) * (m as u64) + carry;
        *limb = t as u32;
        carry = t >> 32;
    }
    if carry > 0 {
        a.push(carry as u32);
    }
}

fn bitlen(a: &[u32]) -> u64 {
    let top = *a.last().unwrap();
    32 * (a.len() as u64 - 1) + (32 - top.leading_zeros()) as u64
}

fn trim(a: &mut Vec<u32>) {
    while a.len() > 1 && *a.last().unwrap() == 0 {
        a.pop();
    }
}

/// big − 2^e（要求 big > 2^e）
fn sub_pow2(big: &[u32], e: u32) -> Vec<u32> {
    let mut d = big.to_vec();
    let mut i = e as usize / 32;
    let mut sub: u64 = 1u64 << (e % 32);
    while sub > 0 {
        let cur = d[i] as u64;
        if cur >= sub {
            d[i] = (cur - sub) as u32;
            sub = 0;
        } else {
            d[i] = (cur + (1u64 << 32) - sub) as u32;
            sub = 1;
            i += 1;
        }
    }
    trim(&mut d);
    d
}

/// 2^e − small（要求 2^e > small）
fn pow2_sub(e: u32, small: &[u32]) -> Vec<u32> {
    let nl = e as usize / 32 + 1;
    let mut d = vec![0u32; nl];
    d[e as usize / 32] = 1u32 << (e % 32);
    let mut borrow = 0i64;
    for i in 0..nl {
        let b = if i < small.len() { small[i] as i64 } else { 0 };
        let mut t = d[i] as i64 - b - borrow;
        if t < 0 {
            t += 1i64 << 32;
            borrow = 1;
        } else {
            borrow = 0;
        }
        d[i] = t as u32;
    }
    assert!(borrow == 0);
    trim(&mut d);
    d
}

/// 若 p | d 则 d /= p 并返回 true
fn try_div(d: &mut Vec<u32>, q: &mut Vec<u32>, p: u32) -> bool {
    q.clear();
    q.resize(d.len(), 0);
    let mut rem: u64 = 0;
    for i in (0..d.len()).rev() {
        let cur = (rem << 32) | d[i] as u64;
        q[i] = (cur / p as u64) as u32;
        rem = cur % p as u64;
    }
    if rem != 0 {
        return false;
    }
    std::mem::swap(d, q);
    trim(d);
    true
}

fn to_u128(a: &[u32]) -> Option<u128> {
    if a.len() > 4 {
        return None;
    }
    let mut x: u128 = 0;
    for (i, &l) in a.iter().enumerate() {
        x |= (l as u128) << (32 * i);
    }
    Some(x)
}

/// 十进制位数（用最高 64 位估计 log10，边界情形极少）
fn digits(a: &[u32]) -> u64 {
    if let Some(x) = to_u128(a) {
        return x.to_string().len() as u64;
    }
    let n = a.len();
    let top = ((a[n - 1] as u64) << 32 | a[n - 2] as u64) as f64;
    let l10 = top.log10() + (32.0 * (n as f64 - 2.0)) * 2f64.log10();
    l10.floor() as u64 + 1
}

// ---------------- u128 数论（Montgomery，n 为奇数且 < 2^127） ----------------

#[inline]
fn mul_wide(a: u128, b: u128) -> (u128, u128) {
    let (a0, a1) = (a as u64 as u128, a >> 64);
    let (b0, b1) = (b as u64 as u128, b >> 64);
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 64) + (p01 as u64 as u128) + (p10 as u64 as u128);
    let lo = (p00 as u64 as u128) | (mid << 64);
    let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (hi, lo)
}

struct Mont {
    n: u128,
    nneg: u128, // −n^{-1} mod 2^128
    one: u128,  // R mod n
    r2: u128,   // R^2 mod n
}
impl Mont {
    fn new(n: u128) -> Self {
        assert!(n & 1 == 1 && n < (1u128 << 127));
        let mut x = n;
        for _ in 0..7 {
            x = x.wrapping_mul(2u128.wrapping_sub(n.wrapping_mul(x)));
        }
        let one = (u128::MAX % n + 1) % n;
        // r2 = one^2 mod n，用加倍法算一次
        let (mut a, mut b, mut r) = (one, one, 0u128);
        while b > 0 {
            if b & 1 == 1 {
                r += a;
                if r >= n {
                    r -= n;
                }
            }
            a <<= 1;
            if a >= n {
                a -= n;
            }
            b >>= 1;
        }
        Mont { n, nneg: x.wrapping_neg(), one, r2: r }
    }
    #[inline]
    fn redc(&self, hi: u128, lo: u128) -> u128 {
        let u = lo.wrapping_mul(self.nneg);
        let (uh, ul) = mul_wide(u, self.n);
        let carry = if lo.overflowing_add(ul).1 { 1 } else { 0 };
        let mut r = hi + uh + carry;
        if r >= self.n {
            r -= self.n;
        }
        r
    }
    #[inline]
    fn mul(&self, a: u128, b: u128) -> u128 {
        let (h, l) = mul_wide(a, b);
        self.redc(h, l)
    }
    fn to(&self, a: u128) -> u128 {
        self.mul(a % self.n, self.r2)
    }
    fn pow(&self, a: u128, mut e: u128) -> u128 {
        let (mut r, mut b) = (self.one, a);
        while e > 0 {
            if e & 1 == 1 {
                r = self.mul(r, b);
            }
            b = self.mul(b, b);
            e >>= 1;
        }
        r
    }
}

/// Miller–Rabin，前 20 个素数作底：n < 3.3·10^24 时是确定性的，更大时是强概率素数
fn is_prime(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    const B: [u128; 20] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71];
    for &p in &B {
        if n % p == 0 {
            return n == p;
        }
    }
    let m = Mont::new(n);
    let mone = m.n - m.one; // n − 1 的 Montgomery 形式
    let mut d = n - 1;
    let mut s = 0;
    while d & 1 == 0 {
        d >>= 1;
        s += 1;
    }
    'outer: for &a in &B {
        let mut x = m.pow(m.to(a), d);
        if x == m.one || x == mone {
            continue;
        }
        for _ in 1..s {
            x = m.mul(x, x);
            if x == mone {
                continue 'outer;
            }
        }
        return false;
    }
    true
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Pollard–Brent rho（Montgomery 域内迭代；R 与 n 互素，gcd 不受影响），步数上限 limit
fn rho(n: u128, limit: u64) -> Option<u128> {
    let m = Mont::new(n);
    for c in 1..4u128 {
        let cm = m.to(c);
        let f = |x: u128| {
            let y = m.mul(x, x) + cm;
            if y >= n { y - n } else { y }
        };
        let (mut y, mut r, mut q, mut g) = (m.to(2), 1u64, m.one, 1u128);
        let (mut x, mut ys) = (0u128, 0u128);
        let mut steps = 0u64;
        while g == 1 {
            x = y;
            for _ in 0..r {
                y = f(y);
            }
            let mut k = 0;
            while k < r && g == 1 {
                ys = y;
                let mm = 128.min(r - k);
                for _ in 0..mm {
                    y = f(y);
                    let diff = if x > y { x - y } else { y - x };
                    q = m.mul(q, diff);
                }
                g = gcd(q, n);
                k += mm;
                steps += mm;
            }
            r *= 2;
            if steps > limit {
                break;
            }
        }
        if g == n {
            loop {
                ys = f(ys);
                let diff = if x > ys { x - ys } else { ys - x };
                g = gcd(diff, n);
                if g > 1 {
                    break;
                }
            }
        }
        if g > 1 && g < n {
            return Some(g);
        }
    }
    None
}

/// 分解 n（n 为奇数，无 ≤ 10^7 的因子）；素因子放进 out，分不开的放进 left
fn factor_u128(n: u128, out: &mut Vec<u128>, left: &mut Vec<u128>) {
    if n == 1 {
        return;
    }
    if n < 100_000_000_000_000 || is_prime(n) {
        out.push(n);
        return;
    }
    match rho(n, 1 << 22) {
        Some(g) => {
            factor_u128(g, out, left);
            factor_u128(n / g, out, left);
        }
        None => left.push(n),
    }
}

// ---------------- 剩余表 ----------------

fn sieve(n: usize) -> Vec<u32> {
    let mut is = vec![true; n + 1];
    is[0] = false;
    is[1] = false;
    let mut i = 2;
    while i * i <= n {
        if is[i] {
            let mut j = i * i;
            while j <= n {
                is[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    (0..=n).filter(|&k| is[k]).map(|k| k as u32).collect()
}

const TBITS: u32 = 14;
const TSIZE: usize = 1 << TBITS;

struct Table {
    keys: Vec<u64>,
    vals: Vec<u32>,
    gens: Vec<u32>,
    gen: u32,
}
impl Table {
    fn new() -> Self {
        Table { keys: vec![0; TSIZE], vals: vec![0; TSIZE], gens: vec![0; TSIZE], gen: 0 }
    }
    #[inline]
    fn h(x: u64) -> usize {
        (x.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - TBITS)) as usize
    }
    #[inline]
    fn insert(&mut self, x: u64, v: u32) {
        let mut i = Self::h(x);
        loop {
            if self.gens[i] != self.gen {
                self.gens[i] = self.gen;
                self.keys[i] = x;
                self.vals[i] = v;
                return;
            }
            if self.keys[i] == x {
                return;
            }
            i = (i + 1) & (TSIZE - 1);
        }
    }
    #[inline]
    fn get(&self, x: u64) -> Option<u32> {
        let mut i = Self::h(x);
        loop {
            if self.gens[i] != self.gen {
                return None;
            }
            if self.keys[i] == x {
                return Some(self.vals[i]);
            }
            i = (i + 1) & (TSIZE - 1);
        }
    }
}

struct Rows {
    rmax: u32,
    smin: Vec<u32>,
    smax: Vec<u32>,
    offset: Vec<u64>,
    n: u64,
    smax_all: u32,
}

/// d1：2^S ≡ 3^R (mod p)；d3：3^S ≡ 2^R (mod p)。返回命中的 (idx, p)。
fn process(p: u32, d3: bool, rows: &Rows, t: &mut Table, out: &mut Vec<(u32, u32)>) {
    let m = p as u64;
    let (gs, gr) = if d3 { (3u64, 2u64) } else { (2u64, 3u64) };
    t.gen += 1;
    let mut x = 1u64;
    let mut period = 0u32;
    for s in 1..=rows.smax_all {
        x = x * gs % m;
        t.insert(x, s);
        if x == 1 {
            period = s;
            break;
        }
    }
    let mut y = 1u64;
    for r in 1..=rows.rmax {
        y = y * gr % m;
        let Some(s0) = t.get(y) else { continue };
        let (lo, hi) = (rows.smin[r as usize], rows.smax[r as usize]);
        if lo > hi {
            continue;
        }
        let mut emit = |s: u32| {
            let idx = rows.offset[r as usize] + (s - lo) as u64;
            if idx < rows.n {
                out.push((idx as u32, p));
            }
        };
        if period == 0 {
            if s0 >= lo && s0 <= hi {
                emit(s0);
            }
        } else {
            let k = (s0 as i64 - lo as i64).rem_euclid(period as i64) as u32;
            let mut s = lo + k;
            while s <= hi {
                emit(s);
                s += period;
            }
        }
    }
}

fn main() -> std::io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let n: u64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(1_000_000);
    let d3 = args.get(2).map(|s| s == "d3").unwrap_or(false);
    let outname = args
        .get(3)
        .cloned()
        .unwrap_or_else(|| if d3 { "D3_factor.csv".into() } else { "D1_factor.csv".into() });
    let name = if d3 { "D3 = 3^S − 2^R" } else { "D1 = 2^S − 3^R" };
    let t0 = std::time::Instant::now();

    // 行结构（与 g4_pairs 相同：3^R < 2^S ≤ 16^R / 5^R）
    let mut p3 = vec![1u32];
    let mut p5 = vec![1u32];
    let (mut smin, mut smax, mut offset) = (vec![0u32], vec![0u32], vec![0u64]);
    let mut pow3 = vec![vec![1u32]];
    let mut total = 0u64;
    let mut r = 0u32;
    while total < n {
        r += 1;
        mul_small(&mut p3, 3);
        mul_small(&mut p5, 5);
        let lo = bitlen(&p3) as i64;
        let hi = 4 * r as i64 - bitlen(&p5) as i64;
        smin.push(lo as u32);
        smax.push(hi.max(0) as u32);
        offset.push(total);
        pow3.push(p3.clone());
        total += (hi - lo + 1).max(0) as u64;
    }
    let rmax = r;
    let smax_all = *smax.iter().max().unwrap();
    if d3 {
        while (pow3.len() as u32) <= smax_all {
            let mut b = pow3.last().unwrap().clone();
            mul_small(&mut b, 3);
            pow3.push(b);
        }
    }
    let rows = Rows { rmax, smin, smax, offset, n, smax_all };
    let mut rs = vec![(0u32, 0u32); n as usize];
    for r in 1..=rmax {
        let (lo, hi) = (rows.smin[r as usize], rows.smax[r as usize]);
        if lo > hi {
            continue;
        }
        for s in lo..=hi {
            let idx = rows.offset[r as usize] + (s - lo) as u64;
            if idx < n {
                rs[idx as usize] = (r, s);
            }
        }
    }

    let primes: Vec<u32> = sieve(PMAX).into_iter().filter(|&p| p >= 5).collect();
    println!("{name}；N = {n} 组，R ≤ {rmax}，S ≤ {smax_all}；试除素数 5..=10^7 共 {} 个", primes.len());

    let nt = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    let mut hits: Vec<(u32, u32)> = thread::scope(|sc| {
        let hs: Vec<_> = (0..nt)
            .map(|tid| {
                let primes = &primes;
                let rows = &rows;
                sc.spawn(move || {
                    let mut t = Table::new();
                    let mut out = Vec::new();
                    for &p in primes.iter().skip(tid).step_by(nt) {
                        process(p, d3, rows, &mut t, &mut out);
                    }
                    out
                })
            })
            .collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    hits.sort_unstable();
    println!("p | D（p ≤ 10^7）的 (组, p) 共 {} 个，用时 {:.1}s", hits.len(), t0.elapsed().as_secs_f64());

    // 每组：构造 D，除尽小素数，处理余因子
    let mut start = vec![0usize; n as usize + 1];
    {
        let mut j = 0;
        for i in 0..n as usize {
            start[i] = j;
            while j < hits.len() && hits[j].0 as usize == i {
                j += 1;
            }
        }
        start[n as usize] = hits.len();
    }
    struct Res {
        line: String,
        full: bool,
        cof_digits: u64,
        dig: u64,
        nfac: usize,
    }
    let mut results: Vec<(usize, Res)> = thread::scope(|sc| {
        let hs: Vec<_> = (0..nt)
            .map(|tid| {
                let (hits, start, rs, pow3) = (&hits, &start, &rs, &pow3);
                sc.spawn(move || {
                    let mut out = Vec::new();
                    let mut q = Vec::new();
                    for i in (tid..n as usize).step_by(nt) {
                        let (r, s) = rs[i];
                        let mut d = if d3 {
                            sub_pow2(&pow3[s as usize], r)
                        } else {
                            pow2_sub(s, &pow3[r as usize])
                        };
                        let dig = digits(&d);
                        let mut fac: Vec<(u128, u32)> = Vec::new();
                        for &(_, p) in &hits[start[i]..start[i + 1]] {
                            let mut a = 0;
                            while try_div(&mut d, &mut q, p) {
                                a += 1;
                            }
                            assert!(a > 0, "表说 {p} | D 但除不尽：R={r} S={s}");
                            fac.push((p as u128, a));
                        }
                        let mut left: Vec<u128> = Vec::new();
                        let mut big_cof = false;
                        let cof_digits;
                        match to_u128(&d) {
                            Some(c) if c < (1u128 << 127) => {
                                let mut ps = Vec::new();
                                factor_u128(c, &mut ps, &mut left);
                                ps.sort_unstable();
                                for p in ps {
                                    match fac.last_mut() {
                                        Some(l) if l.0 == p => l.1 += 1,
                                        _ => fac.push((p, 1)),
                                    }
                                }
                                cof_digits = left.iter().map(|x| x.to_string().len() as u64).sum();
                            }
                            _ => {
                                big_cof = true;
                                cof_digits = digits(&d);
                            }
                        }
                        let mut parts: Vec<String> = fac
                            .iter()
                            .map(|&(p, a)| if a == 1 { p.to_string() } else { format!("{p}^{a}") })
                            .collect();
                        for c in &left {
                            parts.push(format!("C{}", c.to_string().len()));
                        }
                        if big_cof {
                            parts.push(format!("C{cof_digits}"));
                        }
                        let full = !big_cof && left.is_empty();
                        let nfac = fac.len();
                        let line = format!(
                            "{r},{s},{dig},{},{},{}",
                            parts.join("*"),
                            if full { 0 } else { cof_digits },
                            if full { "full" } else { "partial" }
                        );
                        out.push((i, Res { line, full, cof_digits, dig, nfac }));
                    }
                    out
                })
            })
            .collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    results.sort_unstable_by_key(|x| x.0);
    let results: Vec<Res> = results.into_iter().map(|x| x.1).collect();

    let mut f = BufWriter::new(File::create(&outname)?);
    writeln!(f, "R,S,digits_D,factorization,cofactor_digits,status")?;
    for x in &results {
        writeln!(f, "{}", x.line)?;
    }
    f.flush()?;

    let nfull = results.iter().filter(|x| x.full).count();
    let maxfull = results.iter().filter(|x| x.full).map(|x| x.dig).max().unwrap_or(0);
    let avg_known: f64 = results
        .iter()
        .map(|x| 1.0 - x.cof_digits as f64 / x.dig as f64)
        .sum::<f64>()
        / results.len() as f64;
    let mean_nfac = results.iter().map(|x| x.nfac as f64).sum::<f64>() / results.len() as f64;
    println!("\n前 30 组：");
    for x in results.iter().take(30) {
        println!("  {}", x.line);
    }
    println!(
        "\n完全分解 {nfull} / {} 组；完全分解的 D 最多 {maxfull} 位；已知因子平均占 D 位数的 {:.4}%；平均不同小素因子个数 {:.3}",
        results.len(),
        avg_known * 100.0,
        mean_nfac
    );
    println!("输出 {outname}，总用时 {:.1}s", t0.elapsed().as_secs_f64());
    Ok(())
}
