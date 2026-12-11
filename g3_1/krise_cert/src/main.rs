// 两段 / 三段上升界的 2-进证书：精确计算 M₂(N)、M₃(N)，不枚举 n。
//
// 记号（与 krise/ 相同）：奇数 n < 2^N，n + 1 = 2^{k₀}a（a 奇，1 ≤ a ≤ 2^A，A = N − k₀），
// 3^{k₀}a − 1 = 2^{ℓ₀}·(奇数 n₁)，n₁ + 1 = 2^{k₁}a₁，3^{k₁}a₁ − 1 = 2^{ℓ₁}·n₂，n₂ + 1 = 2^{k₂}a₂。
//
// 2-进形式（w = 3^{−k₀}，g = 3^{−(k₀+k₁)}）：
//   r = w·(1 − 2^{ℓ₀})                  ：a ≡ r (mod 2^{ℓ₀+K₁}) ⇔ ℓ₀ 恰好、k₁ ≥ K₁
//   q = r + 2^{ℓ₀+k₁}·g
//   ρ = q − 2^{ℓ₀+k₁+ℓ₁}·g              ：a ≡ ρ (mod 2^{P+K₂}) ⇔ ℓ₀, k₁, ℓ₁ 恰好、k₂ ≥ K₂（P = ℓ₀+k₁+ℓ₁）
// 剩余类 x (mod 2^j) 中有 1 ≤ a ≤ 2^A（A ≥ 1，x 奇）⇔ j ≤ A，或 x 的第 A..j−1 位全为 0。
// 记 J(x) = x 在第 A 位及以上的最低 1 位的位置，则
//   K₁max = J(r) − ℓ₀，K₂max = J(ρ) − P。
// 可行的取值范围（翻转位论证：x − 2^t·奇数 与 x 在 t 以下相同、第 t 位相反）：
//   ℓ₀ ∈ [1, A−1] ∪ {J(w)}，k₁ ∈ [1, A−ℓ₀−1] ∪ {J(r) − ℓ₀}，ℓ₁ ∈ [1, A−ℓ₀−k₁−1] ∪ {J(q) − ℓ₀ − k₁}。
// k₀ = N 时 a = 1，取 A = 1（a ≤ 2 且奇 ⇔ a = 1）。
//
// 所有数取模 2^W（W = 64·L ≥ N + margin）。若某个 J 超出 W，报错（加大 margin 重跑）。
//
// 用法：krise_cert N [N2 ...]           输出 N, M2, M3, 用时, 见证
//       krise_cert --range a b [step]

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

type Big = Vec<u64>;

fn inv3(l: usize) -> Big {
    let mut v = vec![0xAAAA_AAAA_AAAA_AAAAu64; l];
    v[0] = 0xAAAA_AAAA_AAAA_AAABu64;
    v
}

fn mul_mod(a: &Big, b: &Big) -> Big {
    let l = a.len();
    let mut r = vec![0u64; l];
    for i in 0..l {
        if a[i] == 0 {
            continue;
        }
        let mut carry: u128 = 0;
        for j in 0..(l - i) {
            let t = r[i + j] as u128 + (a[i] as u128) * (b[j] as u128) + carry;
            r[i + j] = t as u64;
            carry = t >> 64;
        }
    }
    r
}

/// limb k of (x << s), mod 2^W
#[inline]
fn shl_limb(x: &Big, s: usize, k: usize) -> u64 {
    let (q, b) = (s / 64, s % 64);
    if k < q {
        return 0;
    }
    let i = k - q;
    let lo = x[i] << b;
    if b == 0 || i == 0 {
        lo
    } else {
        lo | (x[i - 1] >> (64 - b))
    }
}

fn add_shl(a: &Big, x: &Big, s: usize) -> Big {
    let l = a.len();
    let mut r = vec![0u64; l];
    let mut c = 0u64;
    for k in 0..l {
        let (t1, o1) = a[k].overflowing_add(shl_limb(x, s, k));
        let (t2, o2) = t1.overflowing_add(c);
        r[k] = t2;
        c = (o1 as u64) + (o2 as u64);
    }
    r
}

fn sub_shl(a: &Big, x: &Big, s: usize) -> Big {
    let l = a.len();
    let mut r = vec![0u64; l];
    let mut bw = 0u64;
    for k in 0..l {
        let (t1, o1) = a[k].overflowing_sub(shl_limb(x, s, k));
        let (t2, o2) = t1.overflowing_sub(bw);
        r[k] = t2;
        bw = (o1 as u64) + (o2 as u64);
    }
    r
}

/// lowest set bit at position ≥ a, or None
fn jstar(x: &Big, a: usize) -> Option<usize> {
    let l = x.len();
    let mut k = a / 64;
    if k >= l {
        return None;
    }
    let first = x[k] & (!0u64 << (a % 64));
    if first != 0 {
        return Some(k * 64 + first.trailing_zeros() as usize);
    }
    k += 1;
    while k < l {
        if x[k] != 0 {
            return Some(k * 64 + x[k].trailing_zeros() as usize);
        }
        k += 1;
    }
    None
}

/// J(q − (g << p)) without materializing: limbs from p/64 upward with borrow.
fn jstar_sub(q: &Big, g: &Big, p: usize, a: usize) -> Option<usize> {
    let l = q.len();
    let k0 = p / 64;
    let mut bw = 0u64;
    for k in k0..l {
        let (t1, o1) = q[k].overflowing_sub(shl_limb(g, p, k));
        let (t2, o2) = t1.overflowing_sub(bw);
        bw = (o1 as u64) + (o2 as u64);
        let base = k * 64;
        if base + 64 <= a {
            continue;
        }
        let m = if base >= a { t2 } else { t2 & (!0u64 << (a - base)) };
        if m != 0 {
            return Some(base + m.trailing_zeros() as usize);
        }
    }
    None
}

#[derive(Clone, Copy, Default, Debug)]
struct Best {
    m2: usize,
    m3: usize,
    w3: (usize, usize, usize, usize, usize), // k0, l0, k1, l1, K2
}

fn certify(n: usize, margin: usize, threads: usize) -> Result<(Best, u64), String> {
    let l = (n + margin + 63) / 64;
    let w_bits = 64 * l;
    // 3^{−s} 表，s ≤ smax（k₀ + k₁ ≤ J(r) ≤ W）
    let smax = w_bits + 2;
    let i3 = inv3(l);
    let mut tab: Vec<Big> = Vec::with_capacity(smax + 1);
    let mut one = vec![0u64; l];
    one[0] = 1;
    tab.push(one);
    for s in 1..=smax {
        let nx = mul_mod(&tab[s - 1], &i3);
        tab.push(nx);
    }
    let tab = &tab;
    let next = AtomicUsize::new(0);
    let result: Mutex<Result<(Best, u64), String>> = Mutex::new(Ok((Best::default(), 0)));
    // k₀ 从 1（最重）开始分配
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut best = Best::default();
                let mut iters = 0u64;
                let mut err: Option<String> = None;
                'outer: loop {
                    let k0 = next.fetch_add(1, Ordering::Relaxed) + 1;
                    if k0 > n {
                        break;
                    }
                    let a = if k0 >= n { 1 } else { n - k0 };
                    let w = &tab[k0];
                    let mut l0s: Vec<usize> = (1..a).collect();
                    match jstar(w, a) {
                        Some(j) => l0s.push(j),
                        None => { err = Some(format!("J(w) overflow at k0={}", k0)); break 'outer; }
                    }
                    for &l0 in &l0s {
                        let r = sub_shl(w, w, l0);
                        let jr = match jstar(&r, a) {
                            Some(j) => j,
                            None => { err = Some(format!("J(r) overflow k0={} l0={}", k0, l0)); break 'outer; }
                        };
                        debug_assert!(jr > l0);
                        let s2 = k0 + jr - l0;
                        if s2 > best.m2 {
                            best.m2 = s2;
                        }
                        let mut k1s: Vec<usize> = if a > l0 + 1 { (1..(a - l0)).collect() } else { vec![] };
                        k1s.push(jr - l0);
                        for &k1 in &k1s {
                            let s = k0 + k1;
                            if s > smax {
                                err = Some("table overflow".into());
                                break 'outer;
                            }
                            let g = &tab[s];
                            let q = add_shl(&r, g, l0 + k1);
                            let jq = match jstar(&q, a) {
                                Some(j) => j,
                                None => { err = Some(format!("J(q) overflow k0={} l0={} k1={}", k0, l0, k1)); break 'outer; }
                            };
                            debug_assert!(jq > l0 + k1);
                            // ℓ₁ ∈ [1, A−ℓ₀−k₁−1]（自由）∪ {J(q) − ℓ₀ − k₁}（特殊值，必大于自由区间）
                            let free_hi = if a > l0 + k1 + 1 { a - l0 - k1 } else { 1 };
                            let special = jq - l0 - k1;
                            for l1 in 1..=free_hi {
                                let l1v = if l1 < free_hi { l1 } else { special };
                                {
                                    let p = l0 + k1 + l1v;
                                    iters += 1;
                                    let jr3 = match jstar_sub(&q, g, p, a) {
                                        Some(j) => j,
                                        None => { err = Some(format!("J(rho) overflow k0={} l0={} k1={} l1={}", k0, l0, k1, l1v)); break 'outer; }
                                    };
                                    debug_assert!(jr3 > p);
                                    let k2 = jr3 - p;
                                    let s3 = k0 + k1 + k2;
                                    if s3 > best.m3 {
                                        best.m3 = s3;
                                        best.w3 = (k0, l0, k1, l1v, k2);
                                    }
                                }
                            }
                        }
                    }
                }
                let mut g = result.lock().unwrap();
                if let Some(e) = err {
                    *g = Err(e);
                } else if let Ok((b, it)) = g.as_mut() {
                    *it += iters;
                    if best.m2 > b.m2 { b.m2 = best.m2; }
                    if best.m3 > b.m3 { b.m3 = best.m3; b.w3 = best.w3; }
                }
            });
        }
    });
    result.into_inner().unwrap()
}

/// 用见证构造 n 并直接模拟（N ≤ 80 时用 u128）。
fn check_witness(n: usize, w3: (usize, usize, usize, usize, usize)) -> Option<usize> {
    if n > 80 {
        return None;
    }
    let (k0, l0, k1, l1, k2) = w3;
    let a_lim: u128 = if k0 >= n { 1 } else { 1u128 << (n - k0) };
    // a ≡ ρ (mod 2^{P+K2})：用 u128 2-进算 ρ
    let m = l0 + k1 + l1 + k2;
    if m > 127 { return None; }
    let modm: u128 = if m == 128 { u128::MAX } else { (1u128 << m) - 1 };
    let inv3m = |s: usize| -> u128 { // 3^{-s} mod 2^m
        let mut x: u128 = 1;
        let i3: u128 = {
            // inverse of 3 mod 2^128
            let mut y: u128 = 1;
            for _ in 0..7 { y = y.wrapping_mul(2u128.wrapping_sub(3u128.wrapping_mul(y))); }
            y
        };
        for _ in 0..s { x = x.wrapping_mul(i3); }
        x
    };
    let w = inv3m(k0);
    let g = inv3m(k0 + k1);
    let r = w.wrapping_sub(w.wrapping_shl(l0 as u32));
    let q = r.wrapping_add(g.wrapping_shl((l0 + k1) as u32));
    let rho = q.wrapping_sub(g.wrapping_shl((l0 + k1 + l1) as u32)) & modm;
    if rho > a_lim { return None; }
    let nn: u128 = (rho << k0) - 1;
    // simulate 3 rises
    let mut x = nn;
    let mut sum = 0usize;
    for _ in 0..3 {
        let ki = (x + 1).trailing_zeros();
        let a = (x + 1) >> ki;
        let y = 3u128.pow(ki) * a - 1;
        x = y >> y.trailing_zeros();
        sum += ki as usize;
    }
    Some(sum)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(4);
    let mut ns: Vec<usize> = Vec::new();
    if args.get(1).map(|s| s == "--range").unwrap_or(false) {
        let a: usize = args[2].parse().unwrap();
        let b: usize = args[3].parse().unwrap();
        let st: usize = args.get(4).map(|s| s.parse().unwrap()).unwrap_or(1);
        let mut x = a;
        while x <= b { ns.push(x); x += st; }
    } else {
        for s in &args[1..] { ns.push(s.parse().unwrap()); }
    }
    println!("N,M2,M3,iters,seconds,witness(k0;l0;k1;l1;k2),witness_check");
    for &n in &ns {
        let t0 = Instant::now();
        let mut margin = 128;
        let (best, iters) = loop {
            match certify(n, margin, threads) {
                Ok(x) => break x,
                Err(e) => { eprintln!("N={}: {} -> margin {}", n, e, margin * 2); margin *= 2; }
            }
        };
        let chk = check_witness(n, best.w3).map(|s| s.to_string()).unwrap_or("-".into());
        let (k0, l0, k1, l1, k2) = best.w3;
        println!("{},{},{},{},{:.3},{};{};{};{};{},{}", n, best.m2, best.m3, iters,
            t0.elapsed().as_secs_f64(), k0, l0, k1, l1, k2, chk);
    }
}
