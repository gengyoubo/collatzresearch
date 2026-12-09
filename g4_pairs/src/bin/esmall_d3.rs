//! 与 esmall 相同的 1,000,000 组 (R,S)（同序），但对 D3 = 3^S − 2^R 计算
//!   E_small(P, D3) = Σ_{p | D3, p ≤ P} (v_p(D3) − 1)·ln p ，P = 10^4, 10^5, 10^6, 10^7。
//!
//! 说明：D2 = 3^R − 2^S = −D1、D4 = 2^R − 3^S = −D3，绝对值相同，素因子分解相同，
//! 所以只需算 D1（esmall）与 D3（本程序）。
//!
//! 方法同 esmall，把 2、3 的角色互换：对每个素数 p（5 ≤ p ≤ 10^7；D3 为奇数且 3 ∤ D3），
//!   m = p²，把 3^S mod m（S = 1..S_max）放进哈希表（若 ord_m(3) ≤ S_max 则记周期），
//!   再对 R = 1..R_max 算 2^R mod m 查表，得到满足 p² | 3^S − 2^R 的 S。
//! 命中后用大整数精确算 v_p(D3)。
//!
//! 用法：esmall_d3 [N，默认 1000000] [R 区间宽度，默认 500]
//! 输出：esmall_D3_bins.csv、esmall_D3_hits_all.csv、esmall_D3_hits_p_gt_1e4.csv

use std::fs::File;
use std::io::{BufWriter, Write};
use std::thread;

const THRESH: [u64; 4] = [10_000, 100_000, 1_000_000, 10_000_000];
const PMAX: usize = 10_000_000;

#[derive(Clone)]
struct Big(Vec<u32>);
impl Big {
    fn mul_small(&mut self, m: u32) {
        let mut carry: u64 = 0;
        for limb in self.0.iter_mut() {
            let t = (*limb as u64) * (m as u64) + carry;
            *limb = t as u32;
            carry = t >> 32;
        }
        if carry > 0 {
            self.0.push(carry as u32);
        }
    }
    fn bitlen(&self) -> u64 {
        let top = *self.0.last().unwrap();
        32 * (self.0.len() as u64 - 1) + (32 - top.leading_zeros()) as u64
    }
}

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

/// v_p(3^s − 2^r)，p3s = 3^s 的 limbs（要求 3^s > 2^r）。
fn valuation(p3s: &[u32], r: u32, p: u32) -> u32 {
    let mut d = p3s.to_vec();
    let mut i = r as usize / 32;
    assert!(i < d.len());
    let mut sub: u64 = 1u64 << (r % 32);
    while sub > 0 {
        assert!(i < d.len(), "3^S ≤ 2^R");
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
    while d.len() > 1 && *d.last().unwrap() == 0 {
        d.pop();
    }
    assert!(!(d.len() == 1 && d[0] == 0), "D3 = 0");
    let mut v = 0;
    let mut q = vec![0u32; d.len()];
    loop {
        let mut rem: u64 = 0;
        for i in (0..d.len()).rev() {
            let cur = (rem << 32) | d[i] as u64;
            q[i] = (cur / p as u64) as u32;
            rem = cur % p as u64;
        }
        if rem != 0 {
            return v;
        }
        v += 1;
        std::mem::swap(&mut d, &mut q);
        while d.len() > 1 && *d.last().unwrap() == 0 {
            d.pop();
        }
        q.truncate(d.len());
    }
}

#[derive(Clone, Copy)]
struct Hit {
    idx: u32,
    r: u32,
    s: u32,
    p: u32,
    v: u32,
}

struct Rows {
    rmax: u32,
    smin: Vec<u32>,
    smax: Vec<u32>,
    offset: Vec<u64>,
    n: u64,
    smax_all: u32,
    /// p3s[s] = 3^s 的 limbs，s = 0..=smax_all
    p3s: Vec<Vec<u32>>,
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

fn process(p: u32, rows: &Rows, t: &mut Table, out: &mut Vec<Hit>) {
    let m = p as u64 * p as u64;
    t.gen += 1;
    // 3^S mod m，S = 1..smax_all
    let mut x = 1u64;
    let mut period = 0u32;
    for s in 1..=rows.smax_all {
        x = x * 3 % m;
        t.insert(x, s);
        if x == 1 {
            period = s;
            break;
        }
    }
    // 2^R mod m
    let mut y = 1u64;
    for r in 1..=rows.rmax {
        y <<= 1;
        if y >= m {
            y -= m;
        }
        let Some(s0) = t.get(y) else { continue };
        let (lo, hi) = (rows.smin[r as usize], rows.smax[r as usize]);
        if lo > hi {
            continue;
        }
        let mut emit = |s: u32| {
            let idx = rows.offset[r as usize] + (s - lo) as u64;
            if idx < rows.n {
                let v = valuation(&rows.p3s[s as usize], r, p);
                assert!(v >= 2, "p={p} R={r} S={s}: 表说 p²|D3 但 v={v}");
                out.push(Hit { idx: idx as u32, r, s, p, v });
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
    let width: u32 = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(500);
    let t0 = std::time::Instant::now();

    // 行结构（与 g4_pairs / esmall 相同的精确判定：3^R < 2^S ≤ 16^R / 5^R）
    let mut p3b = Big(vec![1]);
    let mut p5b = Big(vec![1]);
    let (mut smin, mut smax, mut offset) = (vec![0u32], vec![0u32], vec![0u64]);
    let mut total = 0u64;
    let mut r = 0u32;
    while total < n {
        r += 1;
        p3b.mul_small(3);
        p5b.mul_small(5);
        let lo = p3b.bitlen() as i64;
        let hi = 4 * r as i64 - p5b.bitlen() as i64;
        smin.push(lo as u32);
        smax.push(hi.max(0) as u32);
        offset.push(total);
        total += (hi - lo + 1).max(0) as u64;
    }
    let rmax = r;
    let smax_all = *smax.iter().max().unwrap();
    let mut p3s = Vec::with_capacity(smax_all as usize + 1);
    let mut b = Big(vec![1]);
    p3s.push(b.0.clone());
    for _ in 1..=smax_all {
        b.mul_small(3);
        p3s.push(b.0.clone());
    }
    let rows = Rows { rmax, smin, smax, offset, n, smax_all, p3s };

    let primes: Vec<u32> = sieve(PMAX).into_iter().filter(|&p| p >= 5).collect();
    println!(
        "D3 = 3^S − 2^R；N = {n} 组，R ≤ {rmax}，S ≤ {smax_all}；素数 5..=10^7 共 {} 个",
        primes.len()
    );

    let nt = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    let mut hits: Vec<Hit> = thread::scope(|sc| {
        let hs: Vec<_> = (0..nt)
            .map(|tid| {
                let primes = &primes;
                let rows = &rows;
                sc.spawn(move || {
                    let mut t = Table::new();
                    let mut out = Vec::new();
                    for &p in primes.iter().skip(tid).step_by(nt) {
                        process(p, rows, &mut t, &mut out);
                    }
                    out
                })
            })
            .collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    hits.sort_by_key(|h| (h.idx, h.p));
    println!(
        "找到 p² | D3 的 (pair, p) 共 {} 个，用时 {:.1}s",
        hits.len(),
        t0.elapsed().as_secs_f64()
    );

    let nn = n as usize;
    let mut e = vec![vec![0f64; nn]; 4];
    for h in &hits {
        let c = (h.v as f64 - 1.0) * (h.p as f64).ln();
        for (k, &th) in THRESH.iter().enumerate() {
            if (h.p as u64) <= th {
                e[k][h.idx as usize] += c;
            }
        }
    }
    let mut rs = vec![(0u32, 0u32); nn];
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
    let factors = |idx: u32, pmax: u64| -> String {
        let a = hits.partition_point(|h| h.idx < idx);
        let mut v = Vec::new();
        for h in &hits[a..] {
            if h.idx != idx {
                break;
            }
            if h.p as u64 <= pmax {
                v.push(if h.v == 2 { format!("{}^2", h.p) } else { format!("{}^{}", h.p, h.v) });
            }
        }
        v.join("*")
    };

    let nbins = (rmax + width - 1) / width;
    let mut csv = BufWriter::new(File::create("esmall_D3_bins.csv")?);
    writeln!(
        csv,
        "R_lo,R_hi,P,max_E,arg_R,arg_S,max_E_over_R,argr_R,argr_S,nonzero_pairs,square_factors_at_max"
    )?;
    let names = ["1e4", "1e5", "1e6", "1e7"];
    for k in 0..4 {
        println!("\n=== D3，P = {} ===", names[k]);
        println!(
            "{:>11} | {:>9} {:>12} | {:>9} | {:>8} | 最大值处的 p^v（v≥2）",
            "R 区间", "max E", "(R,S)", "max E/R", "E>0组数"
        );
        for b in 0..nbins {
            let rlo = b * width + 1;
            let rhi = ((b + 1) * width).min(rmax);
            let ilo = rows.offset[rlo as usize] as usize;
            let ihi = if rhi == rmax { nn } else { rows.offset[rhi as usize + 1] as usize };
            let (mut best, mut bi, mut bestr, mut bri, mut nz) = (0f64, ilo, 0f64, ilo, 0usize);
            for i in ilo..ihi.min(nn) {
                let x = e[k][i];
                if x > 0.0 {
                    nz += 1;
                }
                if x > best {
                    best = x;
                    bi = i;
                }
                let xr = x / rs[i].0 as f64;
                if xr > bestr {
                    bestr = xr;
                    bri = i;
                }
            }
            let f = factors(bi as u32, THRESH[k]);
            println!(
                "{:>5}–{:<5} | {:>9.4} {:>12} | {:>9.5} | {:>8} | {}",
                rlo,
                rhi,
                best,
                format!("({},{})", rs[bi].0, rs[bi].1),
                bestr,
                nz,
                f
            );
            writeln!(
                csv,
                "{rlo},{rhi},{},{best:.6},{},{},{bestr:.8},{},{},{nz},{f}",
                THRESH[k], rs[bi].0, rs[bi].1, rs[bri].0, rs[bri].1
            )?;
        }
    }
    csv.flush()?;

    let mut big = BufWriter::new(File::create("esmall_D3_hits_p_gt_1e4.csv")?);
    writeln!(big, "R,S,p,v")?;
    println!("\n=== p > 10^4 且 p² | D3 的全部命中 ===");
    for h in hits.iter().filter(|h| h.p as u64 > THRESH[0]) {
        println!(
            "  R={:>4} S={:>4}  p={:>8}  v={}  贡献 {:.4}",
            h.r,
            h.s,
            h.p,
            h.v,
            (h.v as f64 - 1.0) * (h.p as f64).ln()
        );
        writeln!(big, "{},{},{},{}", h.r, h.s, h.p, h.v)?;
    }
    big.flush()?;
    let mut all = BufWriter::new(File::create("esmall_D3_hits_all.csv")?);
    writeln!(all, "R,S,p,v")?;
    for h in &hits {
        writeln!(all, "{},{},{},{}", h.r, h.s, h.p, h.v)?;
    }
    all.flush()?;
    println!("\n总用时 {:.1}s", t0.elapsed().as_secs_f64());
    Ok(())
}
