//! G10 第 1 节两侧不等式的数值筛（G10.md）。
//!
//! 对每个奇数点 x_i（旋转权重 π_i ∝ 2^{m_i/R}，m_i = R·s_i − S·i）核对
//!     1/(3(e^Δ−1)π_i) ≤ x_i < 1/(3ηπ_i)，
//! 以及由此得到的最小元公式
//!     1/(3(e^Δ−1)π_max) ≤ m < 1/(3ηπ_max)，
//!     R·2^{−W}/(3(e^Δ−1)) ≤ m < R/(3η)。
//! 还核对最小元出现在奇数点上。
//!
//! A 部分：长 S ≤ SMAX 的全部 Lyndon 串（本原串的旋转类代表，Duval 生成），D = 2^S − 3^R > 0，
//!         有理循环 x_t = c_t/D，c_t 用递推 2c_{t+1} = 3^{w_t} c_t + w_t D 精确计算（u128）。
//! B 部分：3x+q（q ≤ QMAX，q 奇且 3 ∤ q）从 n ≤ NMAX 出发能到达的全部整数循环，x 换成 x/q；
//!         S ≤ 80 时另用精确整数核对 D·n_0 = q·c_0。
//!
//! 运行：cargo run --release -- [SMAX] [QMAX] [NMAX]   （默认 32 4999 50000）

use std::collections::{HashMap, HashSet};
use std::f64::consts::LN_2;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::thread;

const LN_3: f64 = 1.098_612_288_668_109_8;

#[derive(Clone)]
struct Stat {
    cycles: u64,
    points: u64,
    pt_lo: f64, // min over points of x_i·3(e^Δ−1)π_i − 1   （应 ≥ 0）
    pt_hi: f64, // min over points of 1 − x_i·3ηπ_i         （应 > 0）
    m_lo: f64,  // m·3(e^Δ−1)π_max − 1
    m_hi: f64,  // 1 − m·3ηπ_max
    d_lo: f64,  // m·3(e^Δ−1)·2^W/R − 1
    d_hi: f64,  // 1 − m·3η/R
    min_rho: f64,
    max_rho: f64, // rho = 3Δπ_max·m
    w_pt_lo: String,
    w_pt_hi: String,
    r1_dev: f64, // R = 1 时下界应取等：max |x·3(e^Δ−1)π − 1|
    r1_count: u64,
    bad: u64,
    min_not_odd: u64,
    exact_checked: u64,
    exact_bad: u64,
}

impl Stat {
    fn new() -> Self {
        let inf = f64::INFINITY;
        Stat {
            cycles: 0,
            points: 0,
            pt_lo: inf,
            pt_hi: inf,
            m_lo: inf,
            m_hi: inf,
            d_lo: inf,
            d_hi: inf,
            min_rho: inf,
            max_rho: -inf,
            w_pt_lo: String::new(),
            w_pt_hi: String::new(),
            r1_dev: 0.0,
            r1_count: 0,
            bad: 0,
            min_not_odd: 0,
            exact_checked: 0,
            exact_bad: 0,
        }
    }
    fn merge(&mut self, o: &Stat) {
        self.cycles += o.cycles;
        self.points += o.points;
        if o.pt_lo < self.pt_lo {
            self.pt_lo = o.pt_lo;
            self.w_pt_lo = o.w_pt_lo.clone();
        }
        if o.pt_hi < self.pt_hi {
            self.pt_hi = o.pt_hi;
            self.w_pt_hi = o.w_pt_hi.clone();
        }
        self.m_lo = self.m_lo.min(o.m_lo);
        self.m_hi = self.m_hi.min(o.m_hi);
        self.d_lo = self.d_lo.min(o.d_lo);
        self.d_hi = self.d_hi.min(o.d_hi);
        self.min_rho = self.min_rho.min(o.min_rho);
        self.max_rho = self.max_rho.max(o.max_rho);
        self.r1_dev = self.r1_dev.max(o.r1_dev);
        self.r1_count += o.r1_count;
        self.bad += o.bad;
        self.min_not_odd += o.min_not_odd;
        self.exact_checked += o.exact_checked;
        self.exact_bad += o.exact_bad;
    }
}

fn word_str(w: &[u8], tag: &str) -> String {
    let s: String = w.iter().map(|&b| if b == 1 { '1' } else { '0' }).collect();
    format!("{tag}{s}")
}

/// 核对一个循环：w 为奇偶串（w_t = 1 表示第 t 步为奇数步），xs 为奇数点的值（按位置顺序），
/// all_min 为全部点的最小值。值都已按 q 归一化。
fn check(w: &[u8], xs: &[f64], all_min: f64, st: &mut Stat, tag: &str) {
    let s = w.len() as i64;
    let r = xs.len() as i64;
    let pos: Vec<i64> = (0..w.len()).filter(|&t| w[t] == 1).map(|t| t as i64).collect();
    let mi: Vec<i64> = pos.iter().enumerate().map(|(i, &p)| r * p - s * i as i64).collect();
    let mx = *mi.iter().max().unwrap();
    let mn = *mi.iter().min().unwrap();
    let rf = r as f64;
    let wt: Vec<f64> = mi.iter().map(|&v| ((v - mx) as f64 / rf).exp2()).collect();
    let sum: f64 = wt.iter().sum();
    let pi_max = 1.0 / sum;
    let wspan = (mx - mn) as f64 / rf;
    let delta = s as f64 * LN_2 - rf * LN_3;
    let em1 = delta.exp_m1();
    let eta = -(-delta).exp_m1();
    st.cycles += 1;
    let mut bad = false;
    for (i, &x) in xs.iter().enumerate() {
        let pi = wt[i] / sum;
        let lo = x * 3.0 * em1 * pi - 1.0;
        let hi = 1.0 - x * 3.0 * eta * pi;
        st.points += 1;
        if r == 1 {
            st.r1_dev = st.r1_dev.max(lo.abs());
            st.r1_count += 1;
            if lo.abs() > 1e-12 || hi <= 0.0 {
                bad = true;
            }
            continue;
        }
        if lo < st.pt_lo {
            st.pt_lo = lo;
            st.w_pt_lo = word_str(w, tag);
        }
        if hi < st.pt_hi {
            st.pt_hi = hi;
            st.w_pt_hi = word_str(w, tag);
        }
        if lo < -1e-12 || hi <= 0.0 {
            bad = true;
        }
    }
    let m = xs.iter().cloned().fold(f64::INFINITY, f64::min);
    if all_min < m * (1.0 - 1e-15) {
        st.min_not_odd += 1;
    }
    if r == 1 {
        if bad {
            st.bad += 1;
        }
        return;
    }
    let mlo = m * 3.0 * em1 * pi_max - 1.0;
    let mhi = 1.0 - m * 3.0 * eta * pi_max;
    let dlo = m * 3.0 * em1 * wspan.exp2() / rf - 1.0;
    let dhi = 1.0 - m * 3.0 * eta / rf;
    st.m_lo = st.m_lo.min(mlo);
    st.m_hi = st.m_hi.min(mhi);
    st.d_lo = st.d_lo.min(dlo);
    st.d_hi = st.d_hi.min(dhi);
    let rho = 3.0 * delta * pi_max * m;
    st.min_rho = st.min_rho.min(rho);
    st.max_rho = st.max_rho.max(rho);
    if mlo < -1e-12 || mhi <= 0.0 || dlo < -1e-12 || dhi <= 0.0 {
        bad = true;
    }
    if bad {
        st.bad += 1;
    }
}

/// A 部分：长度 s 的全部 Lyndon 串（Duval 生成）。
fn part_a(s: usize) -> Stat {
    let mut st = Stat::new();
    let mut w: Vec<u8> = vec![0];
    let pow3: Vec<u128> = (0..=s).map(|k| 3u128.pow(k as u32)).collect();
    let two_s: u128 = 1u128 << s;
    let mut xs: Vec<f64> = Vec::with_capacity(s);
    loop {
        if w.len() == s {
            let r = w.iter().filter(|&&b| b == 1).count();
            if r >= 1 && pow3[r] < two_s {
                let d = two_s - pow3[r];
                // c_0 = Σ 2^{s_j} 3^{R−1−j}
                let mut c: u128 = 0;
                let mut j = 0usize;
                for (t, &b) in w.iter().enumerate() {
                    if b == 1 {
                        c += (1u128 << t) * pow3[r - 1 - j];
                        j += 1;
                    }
                }
                xs.clear();
                let mut all_min = u128::MAX;
                for &b in w.iter() {
                    all_min = all_min.min(c);
                    if b == 1 {
                        xs.push(c as f64 / d as f64);
                        let num = 3 * c + d;
                        debug_assert!(num % 2 == 0);
                        c = num / 2;
                    } else {
                        debug_assert!(c % 2 == 0);
                        c /= 2;
                    }
                }
                check(&w, &xs, all_min as f64 / d as f64, &mut st, "");
            }
        }
        let m = w.len();
        while w.len() < s {
            let c = w[w.len() - m];
            w.push(c);
        }
        while let Some(&1) = w.last() {
            w.pop();
        }
        match w.last_mut() {
            None => break,
            Some(l) => *l = 1,
        }
    }
    st
}

fn step(n: u64, q: u64) -> u64 {
    if n & 1 == 1 {
        (3 * n + q) / 2
    } else {
        n / 2
    }
}

/// 3x+q 从 n ≤ nmax 出发能到达的全部循环；返回循环列表与未解决的起点数。
fn cycles_q(q: u64, nmax: u64) -> (Vec<Vec<u64>>, u64) {
    let mut seen: HashSet<u64> = HashSet::new();
    let mut found: Vec<Vec<u64>> = Vec::new();
    let mut unresolved = 0u64;
    let mut path: HashMap<u64, usize> = HashMap::new();
    for n0 in 1..=nmax {
        if seen.contains(&n0) {
            continue;
        }
        path.clear();
        let mut n = n0;
        let mut k = 0usize;
        while !path.contains_key(&n) && !seen.contains(&n) && k < 1_000_000 && n < (1u64 << 61) {
            path.insert(n, k);
            n = step(n, q);
            k += 1;
        }
        if path.contains_key(&n) {
            let mut cyc = vec![n];
            let mut m = step(n, q);
            while m != n {
                cyc.push(m);
                m = step(m, q);
            }
            found.push(cyc);
        } else if !seen.contains(&n) {
            unresolved += 1;
        }
        seen.extend(path.keys());
    }
    (found, unresolved)
}

fn check_q(q: u64, cyc: &[u64], st: &mut Stat) {
    let w: Vec<u8> = cyc.iter().map(|&v| (v & 1) as u8).collect();
    let qf = q as f64;
    let xs: Vec<f64> = cyc.iter().filter(|&&v| v & 1 == 1).map(|&v| v as f64 / qf).collect();
    let all_min = *cyc.iter().min().unwrap() as f64 / qf;
    let s = w.len();
    let r = xs.len();
    // 精确核对 D·n_0 = q·c_0（不溢出时）
    if s <= 80 {
        let pow3 = |k: usize| 3u128.checked_pow(k as u32);
        if let (Some(p3r), Some(two_s)) = (pow3(r), 1u128.checked_shl(s as u32)) {
            if two_s > p3r {
                let d = two_s - p3r;
                let mut c: Option<u128> = Some(0);
                let mut j = 0usize;
                for (t, &b) in w.iter().enumerate() {
                    if b == 1 {
                        c = c.and_then(|cv| {
                            pow3(r - 1 - j)
                                .and_then(|p| p.checked_mul(1u128 << t))
                                .and_then(|v| cv.checked_add(v))
                        });
                        j += 1;
                    }
                }
                if let Some(cv) = c {
                    if let (Some(lhs), Some(rhs)) =
                        (d.checked_mul(cyc[0] as u128), cv.checked_mul(q as u128))
                    {
                        st.exact_checked += 1;
                        if lhs != rhs {
                            st.exact_bad += 1;
                        }
                    }
                }
            }
        }
    }
    check(&w, &xs, all_min, st, &format!("q={q}: "));
}

fn main() {
    let args: Vec<u64> = std::env::args().skip(1).map(|a| a.parse().unwrap()).collect();
    let smax = *args.first().unwrap_or(&32) as usize;
    let qmax = *args.get(1).unwrap_or(&4999);
    let nmax = *args.get(2).unwrap_or(&50000);
    let threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(4);

    // A 部分：每个 S 一个任务，S 从大到小分配
    let next_s = AtomicU64::new(smax as u64);
    let res_a: Mutex<Vec<(usize, Stat)>> = Mutex::new(Vec::new());
    thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let s = next_s.fetch_sub(1, Ordering::SeqCst);
                if s < 2 || s > smax as u64 {
                    break;
                }
                let st = part_a(s as usize);
                res_a.lock().unwrap().push((s as usize, st));
            });
        }
    });
    let mut ra = res_a.into_inner().unwrap();
    ra.sort_by_key(|x| x.0);
    let mut tot_a = Stat::new();
    println!("A. 有理循环：长 S ≤ {smax} 的全部 Lyndon 串（D > 0）");
    println!("   S    循环数      点数   点下界余量   点上界余量   m 下界余量   m 上界余量  违反");
    for (s, st) in &ra {
        if st.cycles == 0 {
            continue;
        }
        if *s >= smax.saturating_sub(5) || *s % 4 == 0 {
            println!(
                "  {:3} {:9} {:10} {:12.3e} {:12.3e} {:12.3e} {:12.3e} {:5}",
                s, st.cycles, st.points, st.pt_lo, st.pt_hi, st.m_lo, st.m_hi, st.bad
            );
        }
        tot_a.merge(st);
    }
    report("A 合计", &tot_a);

    // B 部分：3x+q
    let qs: Vec<u64> = (1..=qmax).step_by(2).filter(|q| q % 3 != 0).collect();
    let idx = AtomicU64::new(0);
    let tot_b: Mutex<(Stat, u64, u64)> = Mutex::new((Stat::new(), 0, 0));
    thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut st = Stat::new();
                let mut unres = 0u64;
                let mut maxs = 0u64;
                loop {
                    let i = idx.fetch_add(1, Ordering::SeqCst) as usize;
                    if i >= qs.len() {
                        break;
                    }
                    let q = qs[i];
                    let (cycs, u) = cycles_q(q, nmax);
                    unres += u;
                    for c in &cycs {
                        maxs = maxs.max(c.len() as u64);
                        check_q(q, c, &mut st);
                    }
                }
                let mut g = tot_b.lock().unwrap();
                g.0.merge(&st);
                g.1 += unres;
                g.2 = g.2.max(maxs);
            });
        }
    });
    let (sb, unres, maxs) = tot_b.into_inner().unwrap();
    println!(
        "\nB. 3x+q 整数循环：q ≤ {qmax}（奇，3 ∤ q），起点 n ≤ {nmax}；未解决起点 {unres}，最长周期 S = {maxs}"
    );
    println!(
        "   精确核对 D·n_0 = q·c_0：{} 个循环，失败 {}",
        sb.exact_checked, sb.exact_bad
    );
    report("B 合计", &sb);
}

fn report(name: &str, st: &Stat) {
    println!("{name}：{} 个循环，{} 个奇数点", st.cycles, st.points);
    println!(
        "   R = 1 的 {} 个循环：下界取等，最大偏差 {:.3e}；以下余量只统计 R ≥ 2",
        st.r1_count, st.r1_dev
    );
    println!(
        "   逐点 1/(3(e^Δ−1)π_i) ≤ x_i：最小余量 {:.3e}（{}）",
        st.pt_lo, st.w_pt_lo
    );
    println!(
        "   逐点 x_i < 1/(3ηπ_i)：最小余量 {:.3e}（{}）",
        st.pt_hi, st.w_pt_hi
    );
    println!(
        "   最小元 1/(3(e^Δ−1)π_max) ≤ m < 1/(3ηπ_max)：余量 {:.3e} / {:.3e}",
        st.m_lo, st.m_hi
    );
    println!(
        "   推论 R·2^(−W)/(3(e^Δ−1)) ≤ m < R/(3η)：余量 {:.3e} / {:.3e}",
        st.d_lo, st.d_hi
    );
    println!(
        "   rho = 3Δπ_max·m ∈ [{:.4}, {:.4}]；最小元不在奇数点：{}；违反：{}",
        st.min_rho, st.max_rho, st.min_not_odd, st.bad
    );
}
