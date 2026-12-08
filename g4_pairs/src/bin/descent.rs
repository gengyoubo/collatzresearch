//! 递降分析：父坐标 (S,R) = (q·s, q·r)，q 为 R、S 的公共奇质因数；
//! D = 2^S − 3^R = A·Q，A = 2^s − 3^r，Q = (X^q − Y^q)/(X − Y)。
//! 平方因子筛选部分取自 esmall.rs（TBITS = 16）；main 为用户提供的代码。
#![allow(dead_code)]

use std::fs::File;
use std::io::{BufWriter, Write};
use std::thread;

const THRESH: [u64; 4] = [10_000, 100_000, 1_000_000, 10_000_000];
const PMAX: usize = 10_000_000;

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

/// v_p(2^s − 3^r)，p3 = 3^r 的 limbs。
fn valuation(p3: &[u32], s: u32, p: u32) -> u32 {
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
    p3: Vec<Vec<u32>>,
}

const TBITS: u32 = 16;
const TSIZE: usize = 1 << TBITS;

/// 开放寻址哈希表（residue -> S），用 generation 计数免清空。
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
    let mut x = 1u64;
    let mut period = 0u32;
    for s in 1..=rows.smax_all {
        x <<= 1;
        if x >= m {
            x -= m;
        }
        t.insert(x, s);
        if x == 1 {
            period = s;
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
                let v = valuation(&rows.p3[r as usize], s, p);
                assert!(v >= 2, "p={p} R={r} S={s}: 表说 p²|D 但 v={v}");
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

#[derive(Clone, Copy)]
struct Triple {
    idx: u32,
    r: u32,
    s: u32,
    q: u32,
}

// 提取所有不同的奇质因数
fn odd_prime_factors(mut n: u32) -> Vec<u32> {
    let mut result = Vec::new();

    while n % 2 == 0 {
        n /= 2;
    }

    let mut p = 3u32;

    while p <= n / p {
        if n % p == 0 {
            result.push(p);

            while n % p == 0 {
                n /= p;
            }
        }

        p += 2;
    }

    if n > 1 {
        result.push(n);
    }

    result
}

// 模快速幂
fn pow_mod(mut a: u64, mut n: u32, m: u64) -> u64 {
    let mut result = 1u64;

    a %= m;

    while n > 0 {
        if n & 1 != 0 {
            result = result * a % m;
        }

        a = a * a % m;
        n >>= 1;
    }

    result
}

// 质数重复贡献
fn contribution(p: u32, v: u32) -> f64 {
    v.saturating_sub(1) as f64 * (p as f64).ln()
}

fn main() -> std::io::Result<()> {
    let args: Vec<String> = std::env::args().collect();

    // 参数：
    // 目标三元组数量，默认 100 万
    // 质数筛选上限，默认 10^7
    let target: usize = args
        .get(1)
        .map(|x| x.parse().unwrap())
        .unwrap_or(1_000_000);

    let pmax: usize = args
        .get(2)
        .map(|x| x.parse().unwrap())
        .unwrap_or(10_000_000);

    assert!(target > 0);
    assert!((5..=10_000_000).contains(&pmax));

    let t0 = std::time::Instant::now();

    // ========================================
    // 第一阶段：生成合法 (s,r,q) 三元组
    //
    // S = qs
    // R = qr
    // q 为奇质数
    //
    // 3^R < 2^S <= (16/5)^R
    // ========================================

    let mut triples: Vec<Triple> =
        Vec::with_capacity(target);

    let mut p3b = Big(vec![1]);
    let mut p5b = Big(vec![1]);

    let mut smin = vec![0u32];
    let mut smax = vec![0u32];
    let mut offset = vec![0u64];
    let mut p3 = vec![vec![1u32]];

    let mut total = 0u64;
    let mut big_r = 0u32;

    while triples.len() < target {
        big_r += 1;

        p3b.mul_small(3);
        p5b.mul_small(5);

        let lo = p3b.bitlen() as u32;

        let hi = (
            4 * big_r as i64
            - p5b.bitlen() as i64
        ).max(0) as u32;

        smin.push(lo);
        smax.push(hi);
        offset.push(total);
        p3.push(p3b.0.clone());

        if lo > hi {
            continue;
        }

        let qs = odd_prime_factors(big_r);

        for big_s in lo..=hi {
            for &q in &qs {
                if big_s % q != 0 {
                    continue;
                }

                if triples.len() >= target {
                    break;
                }

                let idx =
                    total + (big_s - lo) as u64;

                assert!(idx <= u32::MAX as u64);

                triples.push(Triple {
                    idx: idx as u32,
                    r: big_r / q,
                    s: big_s / q,
                    q,
                });
            }

            if triples.len() >= target {
                break;
            }
        }

        total += (hi - lo + 1) as u64;
    }

    let smax_all = *smax.iter().max().unwrap();

    // 原 esmall.rs 的 TBITS 必须改成 16
    assert!(
        (smax_all as usize) * 2 < TSIZE,
        "哈希表容量不足，请增大 TBITS"
    );

    let rows = Rows {
        rmax: big_r,
        smin,
        smax,
        offset,
        n: total,
        smax_all,
        p3,
    };

    println!("=== 三元组生成完成 ===");
    println!("三元组数量: {}", triples.len());
    println!("父坐标数量: {}", total);
    println!("最大 R: {}", big_r);
    println!("最大 S: {}", smax_all);

    // ========================================
    // 第二阶段：筛选父方程的平方质因数
    //
    // D = X^q - Y^q
    // X = 2^s
    // Y = 3^r
    // ========================================

    let primes: Vec<u32> = sieve(pmax)
        .into_iter()
        .filter(|&p| p >= 5)
        .collect();

    let nt = thread::available_parallelism()
        .map(|x| x.get())
        .unwrap_or(8);

    println!("质数上限: {}", pmax);
    println!("质数数量: {}", primes.len());
    println!("线程数量: {}", nt);

    let mut hits: Vec<Hit> = thread::scope(|sc| {
        let hs: Vec<_> = (0..nt)
            .map(|tid| {
                let primes = &primes;
                let rows = &rows;

                sc.spawn(move || {
                    let mut table = Table::new();
                    let mut out = Vec::new();

                    for &p in primes.iter()
                        .skip(tid)
                        .step_by(nt)
                    {
                        process(
                            p,
                            rows,
                            &mut table,
                            &mut out,
                        );
                    }

                    out
                })
            })
            .collect();

        hs.into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect()
    });

    hits.sort_by_key(|h| (h.idx, h.p));

    println!("平方质因数命中: {}", hits.len());
    println!(
        "筛选用时: {:.2}s",
        t0.elapsed().as_secs_f64()
    );

    // ========================================
    // 第三阶段：分解重复因子贡献
    //
    // D = A * Q
    //
    // A = X - Y
    // Q = (X^q - Y^q)/(X-Y)
    //
    // E(D) = E(A) + E(Q)
    //      + ln gcd(A,q)
    //
    // 所有 E 均截断于 pmax
    // ========================================

    let mut csv = BufWriter::new(
        File::create("descent_triples.csv")?
    );

    writeln!(
        csv,
        "s,r,q,S,R,P,\
         E_D,E_minus,E_cyclotomic,E_overlap,\
         normalized_D,normalized_minus,\
         normalized_cyclotomic,\
         K_D,identity_error"
    )?;

    let mut max_k = 0.0f64;
    let mut max_k_triple = triples[0];

    let mut max_normalized = 0.0f64;

    let mut nonzero = 0usize;
    let mut minus_only = 0usize;
    let mut cyclotomic_only = 0usize;
    let mut both = 0usize;
    let mut overlap_count = 0usize;
    let mut overlap_only = 0usize;
    let mut bound_violations = 0usize;

    let mut max_identity_error = 0.0f64;

    for (i, t) in triples.iter().enumerate() {
        let big_s = t.q * t.s;
        let big_r = t.q * t.r;

        let start = hits.partition_point(
            |h| h.idx < t.idx
        );

        let mut e_d = 0.0f64;
        let mut e_minus = 0.0f64;
        let mut e_cyclotomic = 0.0f64;
        let mut e_overlap = 0.0f64;

        for h in &hits[start..] {
            if h.idx != t.idx {
                break;
            }

            let p = h.p;
            let vd = h.v;

            e_d += contribution(p, vd);

            // 检查 p 是否整除 X-Y
            let divides_minus =
                pow_mod(2, t.s, p as u64)
                ==
                pow_mod(3, t.r, p as u64);

            // 利用 LTE 确定两个因子的赋值：
            //
            // 若 p | X-Y：
            // v_p(D) = v_p(X-Y) + v_p(q)
            //
            // 否则：
            // v_p(Q) = v_p(D)

            let (v_minus, v_q) = if divides_minus {
                let extra = u32::from(p == t.q);

                (vd - extra, extra)
            } else {
                (0, vd)
            };

            e_minus += contribution(p, v_minus);
            e_cyclotomic += contribution(p, v_q);

            if v_minus > 0 && v_q > 0 {
                e_overlap += (p as f64).ln();
            }
        }

        // 检查精确递降恒等式
        let identity_error = (
            e_d
            - e_minus
            - e_cyclotomic
            - e_overlap
        ).abs();

        max_identity_error =
            max_identity_error.max(identity_error);

        assert!(
            identity_error < 1e-9,
            "递降恒等式失败: s={} r={} q={}",
            t.s,
            t.r,
            t.q
        );

        // ====================================
        // 归一化
        // ====================================

        let normalized_d =
            e_d / big_r as f64;

        let normalized_minus =
            e_minus / t.r as f64;

        let normalized_cyclotomic =
            e_cyclotomic
            / ((t.q - 1) as f64 * t.r as f64);

        let k_d =
            e_d / (big_r as f64 + 1.0).ln();

        if k_d > max_k {
            max_k = k_d;
            max_k_triple = *t;
        }

        max_normalized =
            max_normalized.max(normalized_d);

        if k_d > 2.0 {
            bound_violations += 1;
        }

        // ====================================
        // 重复贡献流向统计
        // ====================================

        if e_d > 0.0 {
            nonzero += 1;
        }

        match (
            e_minus > 0.0,
            e_cyclotomic > 0.0
        ) {
            (true, false) => minus_only += 1,
            (false, true) => cyclotomic_only += 1,
            (true, true) => both += 1,
            (false, false) => {
                if e_overlap > 0.0 {
                    overlap_only += 1;
                }
            }
        }

        if e_overlap > 0.0 {
            overlap_count += 1;
        }

        writeln!(
            csv,
            "{},{},{},{},{},{},\
             {:.12},{:.12},{:.12},{:.12},\
             {:.12},{:.12},{:.12},\
             {:.12},{:.12e}",
            t.s,
            t.r,
            t.q,
            big_s,
            big_r,
            pmax,
            e_d,
            e_minus,
            e_cyclotomic,
            e_overlap,
            normalized_d,
            normalized_minus,
            normalized_cyclotomic,
            k_d,
            identity_error
        )?;

        if (i + 1) % 100_000 == 0 {
            println!(
                "分析进度: {}/{}",
                i + 1,
                triples.len()
            );
        }
    }

    csv.flush()?;

    // ========================================
    // 第四阶段：输出统计结果
    // ========================================

    println!("\n=== Descent Analysis ===");

    println!("三元组总数: {}", triples.len());
    println!("E_D > 0: {}", nonzero);

    println!(
        "仅减法分支有重复贡献: {}",
        minus_only
    );

    println!(
        "仅分圆分支有重复贡献: {}",
        cyclotomic_only
    );

    println!(
        "两个分支都有重复贡献: {}",
        both
    );

    println!(
        "仅公共因子产生重复贡献: {}",
        overlap_only
    );

    println!(
        "存在公共因子贡献: {}",
        overlap_count
    );

    println!(
        "max E_D/R: {:.12}",
        max_normalized
    );

    println!(
        "max E_D/ln(R+1): {:.12}",
        max_k
    );

    println!(
        "最大 K 坐标: s={} r={} q={}",
        max_k_triple.s,
        max_k_triple.r,
        max_k_triple.q
    );

    println!(
        "对应父坐标: S={} R={}",
        max_k_triple.s * max_k_triple.q,
        max_k_triple.r * max_k_triple.q
    );

    println!(
        "E_D > 2ln(R+1) 的三元组数: {}",
        bound_violations
    );

    println!(
        "最大恒等式误差: {:.12e}",
        max_identity_error
    );

    println!(
        "总用时: {:.2}s",
        t0.elapsed().as_secs_f64()
    );

    println!("输出文件: descent_triples.csv");

    Ok(())
}
