//! g4_abc 的公共部分：坐标行（与 g4_pairs 同序的合法 (R,S)）、大整数、
//! 以及找出所有 p ≤ P 且 p² | D = 2^S − 3^R 的筛法（2^S mod p² 查表）。

use std::thread;

pub const LN2: f64 = std::f64::consts::LN_2;

// ---------------- 大整数 ----------------

pub struct Big(pub Vec<u32>);
impl Big {
    pub fn mul_small(&mut self, m: u32) {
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
    pub fn bitlen(&self) -> u64 {
        let top = *self.0.last().unwrap();
        32 * (self.0.len() as u64 - 1) + (32 - top.leading_zeros()) as u64
    }
}

/// D = 2^s − 3^r（p3 = 3^r 的 limbs，要求 3^r < 2^s），去掉高位 0。
pub fn diff(p3: &[u32], s: u32) -> Vec<u32> {
    let nl = s as usize / 32 + 1;
    assert!(p3.len() <= nl);
    let mut d = vec![0u32; nl];
    d[s as usize / 32] = 1u32 << (s % 32);
    let mut borrow = 0i64;
    for i in 0..nl {
        let b = if i < p3.len() { p3[i] as i64 } else { 0 };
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
    while d.len() > 1 && *d.last().unwrap() == 0 {
        d.pop();
    }
    d
}

/// ln x，x 为 limbs 表示的正整数（用最高 3 个 limb，相对误差 ~1e-16）。
pub fn ln_big(d: &[u32]) -> f64 {
    let n = d.len();
    let mut x = 0f64;
    let k = n.min(3);
    for i in 0..k {
        x = x * 4294967296.0 + d[n - 1 - i] as f64;
    }
    x.ln() + 32.0 * (n - k) as f64 * LN2
}

/// v_p(d)，d 会被消耗。
pub fn valuation_of(mut d: Vec<u32>, p: u32) -> u32 {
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

// ---------------- 素数 ----------------

/// 奇数筛：返回 [5, n] 中的素数。
pub fn primes_from5(n: usize) -> Vec<u32> {
    let half = n / 2 + 1; // 下标 i 表示 2i+1
    let mut comp = vec![false; half];
    let mut i = 1;
    while (2 * i + 1) * (2 * i + 1) <= n {
        if !comp[i] {
            let p = 2 * i + 1;
            let mut j = p * p / 2;
            while j < half {
                comp[j] = true;
                j += p;
            }
        }
        i += 1;
    }
    (2..half)
        .filter(|&i| !comp[i] && 2 * i + 1 <= n && 2 * i + 1 >= 5)
        .map(|i| (2 * i + 1) as u32)
        .collect()
}

// ---------------- 坐标行 ----------------

pub struct Rows {
    pub rmax: u32,
    pub smin: Vec<u32>,
    pub smax: Vec<u32>,
    pub offset: Vec<u64>,
    pub n: u64,
    pub smax_all: u32,
    pub p3: Vec<Vec<u32>>,
}

pub fn build_rows(n: u64) -> Rows {
    let mut p3b = Big(vec![1]);
    let mut p5b = Big(vec![1]);
    let (mut smin, mut smax, mut offset, mut p3) =
        (vec![0u32], vec![0u32], vec![0u64], vec![vec![1u32]]);
    let mut total = 0u64;
    let mut r = 0u32;
    while total < n {
        r += 1;
        p3b.mul_small(3);
        p5b.mul_small(5);
        let lo = p3b.bitlen() as i64; // 3^R < 2^S ⇔ S ≥ bitlen(3^R)
        let hi = 4 * r as i64 - p5b.bitlen() as i64; // 2^S ≤ (16/5)^R ⇔ S ≤ 4R − bitlen(5^R)
        smin.push(lo as u32);
        smax.push(hi.max(0) as u32);
        offset.push(total);
        p3.push(p3b.0.clone());
        total += (hi - lo + 1).max(0) as u64;
    }
    let smax_all = *smax.iter().max().unwrap();
    Rows { rmax: r, smin, smax, offset, n, smax_all, p3 }
}

// ---------------- p² | D 筛选 ----------------

#[derive(Clone, Copy)]
pub struct Hit {
    pub idx: u32,
    pub p: u32,
    pub v: u32,
}

pub const TBITS: u32 = 15;
pub const TSIZE: usize = 1 << TBITS;

/// 开放寻址哈希表（2^S mod p² → S），generation 计数免清空。
pub struct Table {
    keys: Vec<u64>,
    vals: Vec<u32>,
    gens: Vec<u32>,
    gen: u32,
}
impl Table {
    pub fn new() -> Self {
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

/// 找出所有满足 p² | 2^S − 3^R 的 (R,S)。m = p² ≤ 10^16，乘 2、乘 3 不溢出 u64。
pub fn process(p: u32, rows: &Rows, t: &mut Table, out: &mut Vec<Hit>) {
    let m = p as u64 * p as u64;
    t.gen = t.gen.wrapping_add(1);
    if t.gen == 0 {
        t.gens.iter_mut().for_each(|g| *g = 0);
        t.gen = 1;
    }
    let mut x = 1u64;
    let mut period = 0u32;
    for s in 1..=rows.smax_all {
        x <<= 1;
        if x >= m {
            x -= m;
        }
        t.insert(x, s);
        if x == 1 {
            period = s; // ord_{p²}(2) ≤ S_max
            break;
        }
    }
    let mut y = 1u64;
    for r in 1..=rows.rmax {
        y = y * 3 % m;
        let Some(s0) = t.get(y) else { continue };
        let (lo, hi) = (rows.smin[r as usize], rows.smax[r as usize]);
        if lo > hi {
            continue;
        }
        let mut emit = |s: u32| {
            let idx = rows.offset[r as usize] + (s - lo) as u64;
            if idx < rows.n {
                let v = valuation_of(diff(&rows.p3[r as usize], s), p);
                assert!(v >= 2, "p={p} R={r} S={s}: 表说 p²|D 但 v={v}");
                out.push(Hit { idx: idx as u32, p, v });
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


/// 多线程跑完所有素数，返回按 (idx, p) 排序的命中。
pub fn find_hits(rows: &Rows, primes: &[u32]) -> Vec<Hit> {
    assert!((rows.smax_all as usize) * 2 < TSIZE, "哈希表太小");
    let nt = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    let mut hits: Vec<Hit> = thread::scope(|sc| {
        let hs: Vec<_> = (0..nt)
            .map(|tid| {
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
    hits
}

/// 每组的 E_P(D) = Σ (v_p − 1)·ln p。
pub fn excess_of(hits: &[Hit], n: usize) -> Vec<f64> {
    let mut e = vec![0f64; n];
    for h in hits {
        e[h.idx as usize] += (h.v as f64 - 1.0) * (h.p as f64).ln();
    }
    e
}
