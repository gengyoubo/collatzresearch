//! G4（ABC 猜想的 Collatz 特殊形式）的数值检验。
//!
//! G4：∀ε>0 ∃K_ε>0，所有满足 3^R < 2^S ≤ (16/5)^R 的 R,S ≥ 1 都有
//!       2^S ≤ K_ε·(6·rad D)^(1+ε)，D = 2^S − 3^R。
//! 取 abc 三元组 a = 3^R, b = D, c = 2^S（D 与 6 互素，rad(abc) = 6·rad D），质量
//!       q(R,S) = ln 2^S / ln(6·rad D)。
//! 每个 R 只有有限个 S，所以 G4 ⇔ q(R,S) − 1 → 0（R → ∞）。有限计算给不出严格反例，
//! 能看的是：q − 1 与所需的 ln K_ε = max [S ln2 − (1+ε)·ln(6 rad D)] 随 R 的趋势。
//!
//! rad D 无法精确算（D 有几千位）。程序找出所有 p ≤ P 且 p² | D 的素数（筛法同 esmall），
//!       E_P(D) = Σ_{p ≤ P, p² | D} (v_p(D) − 1)·ln p ≤ E(D) = ln D − ln rad D，
//! 用 ln rad D ≤ ln D − E_P 得到 q 的**下界**。真实 q 只会更大，差别只来自 p > P 且 p² | D 的素数。
//! ln D 由大整数 D 的最高 96 位精确算出。
//!
//! 分解：h = S ln2 − ln(6 rad D) = E(D) + B，B = ln(2^S/(6D)) = −ln 6 − ln(1 − 3^R/2^S)（Baker 部分）。
//! 3^R/2^S ∈ [(15/16)^R, 1)，所以 B ∈ (−ln 6, +∞)：S 靠近上界时 D ≈ 2^S，B ≈ −ln 6，q 可以小于 1。
//! G4 ⇔ h = o(R)（等价地 q − 1 → 0）。
//!
//! 用法：g4_abc [N=1000000] [P=100000000] [R 区间宽度=500] [--csv]

use std::fs::File;
use std::io::{BufWriter, Write};
use std::thread;

const LN2: f64 = std::f64::consts::LN_2;
const EPS_LIST: [f64; 7] = [1.0, 0.5, 0.2, 0.1, 0.05, 0.02, 0.01];

// ---------------- 大整数 ----------------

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

/// D = 2^s − 3^r（p3 = 3^r 的 limbs，要求 3^r < 2^s），去掉高位 0。
fn diff(p3: &[u32], s: u32) -> Vec<u32> {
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
fn ln_big(d: &[u32]) -> f64 {
    let n = d.len();
    let mut x = 0f64;
    let k = n.min(3);
    for i in 0..k {
        x = x * 4294967296.0 + d[n - 1 - i] as f64;
    }
    x.ln() + 32.0 * (n - k) as f64 * LN2
}

/// v_p(d)，d 会被消耗。
fn valuation_of(mut d: Vec<u32>, p: u32) -> u32 {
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
fn primes_from5(n: usize) -> Vec<u32> {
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

struct Rows {
    rmax: u32,
    smin: Vec<u32>,
    smax: Vec<u32>,
    offset: Vec<u64>,
    n: u64,
    smax_all: u32,
    p3: Vec<Vec<u32>>,
}

fn build_rows(n: u64) -> Rows {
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
struct Hit {
    idx: u32,
    p: u32,
    v: u32,
}

const TBITS: u32 = 15;
const TSIZE: usize = 1 << TBITS;

/// 开放寻址哈希表（2^S mod p² → S），generation 计数免清空。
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

/// 找出所有满足 p² | 2^S − 3^R 的 (R,S)。m = p² ≤ 10^16，乘 2、乘 3 不溢出 u64。
fn process(p: u32, rows: &Rows, t: &mut Table, out: &mut Vec<Hit>) {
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

// ---------------- 主程序 ----------------

struct PairStat {
    r: u32,
    s: u32,
    e: f64,     // E_P(D)
    b: f64,     // Baker 部分 ln(2^S/(6D))
    lnrad: f64, // ln(6·rad D) 的上界
    q: f64,     // 质量下界
}

fn main() -> std::io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let want_csv = args.iter().any(|a| a == "--csv");
    let pos: Vec<&String> = args.iter().skip(1).filter(|a| !a.starts_with("--")).collect();
    let n: u64 = pos.first().map(|s| s.parse().unwrap()).unwrap_or(1_000_000);
    let pmax: usize = pos.get(1).map(|s| s.parse().unwrap()).unwrap_or(100_000_000);
    let width: u32 = pos.get(2).map(|s| s.parse().unwrap()).unwrap_or(500);
    assert!(pmax >= 5 && pmax <= 100_000_000, "P 须在 [5, 1e8]（p² 要放进 u64）");
    let t0 = std::time::Instant::now();

    let rows = build_rows(n);
    assert!((rows.smax_all as usize) * 2 < TSIZE, "哈希表太小");
    let primes = primes_from5(pmax);
    println!(
        "坐标 {} 组（R ≤ {}，S ≤ {}）；筛平方因子 5 ≤ p ≤ {}，共 {} 个素数",
        n,
        rows.rmax,
        rows.smax_all,
        pmax,
        primes.len()
    );

    // 1. 平方因子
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
    let pmax_hit = hits.iter().map(|h| h.p).max().unwrap_or(0);
    println!(
        "p² | D 命中 {} 个，命中的最大素数 {}，用时 {:.1}s",
        hits.len(),
        pmax_hit,
        t0.elapsed().as_secs_f64()
    );
    let nn = n as usize;
    let mut e = vec![0f64; nn];
    for h in &hits {
        e[h.idx as usize] += (h.v as f64 - 1.0) * (h.p as f64).ln();
    }

    // 2. 每组的质量
    let ln6 = 6f64.ln();
    let mut st: Vec<PairStat> = Vec::with_capacity(nn);
    for r in 1..=rows.rmax {
        let (lo, hi) = (rows.smin[r as usize], rows.smax[r as usize]);
        if lo > hi {
            continue;
        }
        for s in lo..=hi {
            let idx = (rows.offset[r as usize] + (s - lo) as u64) as usize;
            if idx >= nn {
                break;
            }
            let lnd = ln_big(&diff(&rows.p3[r as usize], s));
            let lnc = s as f64 * LN2;
            let lnrad = ln6 + lnd - e[idx];
            st.push(PairStat { r, s, e: e[idx], b: lnc - lnd - ln6, lnrad, q: lnc / lnrad });
        }
    }
    assert_eq!(st.len(), nn);
    let minq = st.iter().map(|x| x.q).fold(f64::INFINITY, f64::min);
    let minb = st.iter().map(|x| x.b).fold(f64::INFINITY, f64::min);
    let nq1 = st.iter().filter(|x| x.q > 1.0).count();
    println!(
        "全部 {} 组：q > 1 的有 {} 组；min(q − 1) = {:.3e}，min B = {:.4}（下确界 −ln 6 = {:.4}）",
        nn, nq1, minq - 1.0, minb, -ln6
    );

    let factors = |i: usize| -> String {
        let a = hits.partition_point(|h| (h.idx as usize) < i);
        hits[a..]
            .iter()
            .take_while(|h| h.idx as usize == i)
            .map(|h| format!("{}^{}", h.p, h.v))
            .collect::<Vec<_>>()
            .join("*")
    };

    // 3. 按 R 区间
    let nbins = ((rows.rmax + width - 1) / width) as usize;
    let bin_of = |r: u32| ((r - 1) / width) as usize;
    let mut bcsv = BufWriter::new(File::create("g4_abc_bins.csv")?);
    write!(bcsv, "R_lo,R_hi,pairs,max_q_minus_1,argq_R,argq_S,mean_q_minus_1,max_h,argh_R,argh_S,max_h_over_R,max_E,max_B")?;
    for eps in EPS_LIST {
        write!(bcsv, ",log10K_eps{eps}")?;
    }
    writeln!(bcsv)?;

    println!("\n=== 各 R 区间（q 为下界；h = S·ln2 − ln(6·rad D) = E + B）===");
    println!(
        "{:>11} | {:>10} {:>12} | {:>10} | {:>8} {:>12} | {:>8} | {:>7} {:>7}",
        "R 区间", "max(q−1)", "(R,S)", "均值(q−1)", "max h", "(R,S)", "max h/R", "max E", "max B"
    );
    let mut bin_k = vec![vec![f64::NEG_INFINITY; EPS_LIST.len()]; nbins];
    let mut bin_karg = vec![vec![0usize; EPS_LIST.len()]; nbins];
    for b in 0..nbins {
        let rlo = b as u32 * width + 1;
        let rhi = ((b as u32 + 1) * width).min(rows.rmax);
        let (mut mq, mut iq, mut sq, mut cnt) = (0f64, 0usize, 0f64, 0usize);
        let (mut mh, mut ih, mut mhr, mut me, mut mb) = (f64::NEG_INFINITY, 0usize, f64::NEG_INFINITY, 0f64, 0f64);
        for (i, x) in st.iter().enumerate().filter(|(_, x)| bin_of(x.r) == b) {
            cnt += 1;
            sq += x.q - 1.0;
            if x.q - 1.0 > mq {
                mq = x.q - 1.0;
                iq = i;
            }
            let h = x.e + x.b;
            if h > mh {
                mh = h;
                ih = i;
            }
            mhr = mhr.max(h / x.r as f64);
            me = me.max(x.e);
            mb = mb.max(x.b);
            let lnc = x.s as f64 * LN2;
            for (k, eps) in EPS_LIST.iter().enumerate() {
                let l = lnc - (1.0 + eps) * x.lnrad;
                if l > bin_k[b][k] {
                    bin_k[b][k] = l;
                    bin_karg[b][k] = i;
                }
            }
        }
        println!(
            "{:>5}–{:<5} | {:>10.6} {:>12} | {:>10.6} | {:>8.3} {:>12} | {:>8.5} | {:>7.3} {:>7.3}",
            rlo,
            rhi,
            mq,
            format!("({},{})", st[iq].r, st[iq].s),
            sq / cnt as f64,
            mh,
            format!("({},{})", st[ih].r, st[ih].s),
            mhr,
            me,
            mb
        );
        write!(
            bcsv,
            "{rlo},{rhi},{cnt},{mq:.9},{},{},{:.9},{mh:.6},{},{},{mhr:.8},{me:.6},{mb:.6}",
            st[iq].r,
            st[iq].s,
            sq / cnt as f64,
            st[ih].r,
            st[ih].s
        )?;
        for k in 0..EPS_LIST.len() {
            write!(bcsv, ",{:.6}", bin_k[b][k] / 10f64.ln())?;
        }
        writeln!(bcsv)?;
    }
    bcsv.flush()?;

    // 4. 所需 K_ε
    println!("\n=== 所需 log10 K_ε = max [S·ln2 − (1+ε)·ln(6·rad D)] / ln10（各 R 区间的最大值）===");
    print!("{:>11} |", "R 区间");
    for eps in EPS_LIST {
        print!(" {:>8}", format!("ε={eps}"));
    }
    println!();
    for b in 0..nbins {
        let rlo = b as u32 * width + 1;
        let rhi = ((b as u32 + 1) * width).min(rows.rmax);
        print!("{:>5}–{:<5} |", rlo, rhi);
        for k in 0..EPS_LIST.len() {
            print!(" {:>8.3}", bin_k[b][k] / 10f64.ln());
        }
        println!();
    }
    println!("{:>11} |", "全局最大处");
    for (k, eps) in EPS_LIST.iter().enumerate() {
        let (bb, val) = (0..nbins)
            .map(|b| (b, bin_k[b][k]))
            .fold((0, f64::NEG_INFINITY), |a, c| if c.1 > a.1 { c } else { a });
        let i = bin_karg[bb][k];
        println!(
            "  ε={:<5} log10 K_ε ≥ {:>8.3}，在 (R,S) = ({},{})；最后一个区间的最大值 {:>8.3}",
            eps,
            val / 10f64.ln(),
            st[i].r,
            st[i].s,
            bin_k[nbins - 1][k] / 10f64.ln()
        );
    }

    // 5. 质量最高的组
    let mut order: Vec<usize> = (0..nn).collect();
    order.sort_by(|&a, &b| st[b].q.partial_cmp(&st[a].q).unwrap());
    let mut tcsv = BufWriter::new(File::create("g4_abc_top.csv")?);
    writeln!(tcsv, "rank,R,S,q_lower,h,E_P,B,square_factors")?;
    println!("\n=== 质量最高的 25 组 ===");
    println!("{:>4} {:>6} {:>6} {:>10} {:>8} {:>8} {:>8}  平方因子", "名次", "R", "S", "q", "h", "E_P", "B");
    for (rank, &i) in order.iter().take(200).enumerate() {
        let x = &st[i];
        let f = factors(i);
        if rank < 25 {
            println!(
                "{:>4} {:>6} {:>6} {:>10.6} {:>8.3} {:>8.3} {:>8.3}  {}",
                rank + 1,
                x.r,
                x.s,
                x.q,
                x.e + x.b,
                x.e,
                x.b,
                f
            );
        }
        writeln!(tcsv, "{},{},{},{:.9},{:.6},{:.6},{:.6},{}", rank + 1, x.r, x.s, x.q, x.e + x.b, x.e, x.b, f)?;
    }
    tcsv.flush()?;

    if want_csv {
        let mut c = BufWriter::new(File::create("g4_abc_pairs.csv")?);
        writeln!(c, "R,S,q_lower,h,E_P,B")?;
        for x in &st {
            writeln!(c, "{},{},{:.9},{:.6},{:.6},{:.6}", x.r, x.s, x.q, x.e + x.b, x.e, x.b)?;
        }
        c.flush()?;
        println!("\n逐组结果写入 g4_abc_pairs.csv");
    }
    println!(
        "\n输出：g4_abc_bins.csv、g4_abc_top.csv；总用时 {:.1}s",
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}
