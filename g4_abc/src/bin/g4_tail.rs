//! E_P(D) 的尾分布与最大值增长（G4 的数值研究）。
//!
//!   F_T(x) = #{(R,S) : R ≤ T, E_P(D) ≥ x} / N(T)，  M(T) = max_{R ≤ T} E_P(D)，
//! 其中 D = 2^S − 3^R，E_P(D) = Σ_{p ≤ P, p² | D} (v_p(D) − 1)·ln p，N(T) 为 R ≤ T 的合法组数。
//!
//! 若 F_T(x) ≈ C·e^{−λx}，则 N(T) 个样本的最大值约在 N(T)·C·e^{−λx} = 1 处，
//! 即 M(T) ≈ (ln N(T) + ln C)/λ ≈ (2/λ)·ln T（因为 N(T) ≈ 0.0466·T²）。
//!
//! 三种 λ 估计：
//!   (a) 对 ln F_T(x) 关于 x 做加权最小二乘（x ≥ 2，权重 = 计数，只用计数 ≥ 30 的点）；
//!   (b) 启发式模型 F ≈ C·e^{−λx}/x（单个素数 p ≥ e^x 满足 p² | D 的概率 ≈ Σ 1/p² ≈ e^{−x}/x），
//!       对 ln(x·F) 做同样的拟合；
//!   (c) 阈值 u 以上的指数分布极大似然：λ̂ = 1 / mean(E − u | E ≥ u)。
//!
//! 用法：g4_tail [N=1000000] [P=100000000]

use std::fs::File;
use std::io::{BufWriter, Write};

use g4_abc::*;

const X_MAX: f64 = 22.0;
const X_STEP: f64 = 0.25;
const FIT_X0: f64 = 2.0;
const MIN_COUNT: usize = 30;

/// 加权最小二乘 y = a + b·x，返回 (a, b, 加权 R²)。
fn wls(xs: &[f64], ys: &[f64], ws: &[f64]) -> (f64, f64, f64) {
    let sw: f64 = ws.iter().sum();
    let mx = xs.iter().zip(ws).map(|(x, w)| x * w).sum::<f64>() / sw;
    let my = ys.iter().zip(ws).map(|(y, w)| y * w).sum::<f64>() / sw;
    let (mut sxy, mut sxx, mut syy) = (0.0, 0.0, 0.0);
    for i in 0..xs.len() {
        let (dx, dy) = (xs[i] - mx, ys[i] - my);
        sxy += ws[i] * dx * dy;
        sxx += ws[i] * dx * dx;
        syy += ws[i] * dy * dy;
    }
    let b = sxy / sxx;
    (my - b * mx, b, sxy * sxy / (sxx * syy))
}

struct Fit {
    lam_a: f64,
    c_a: f64,
    r2_a: f64,
    lam_b: f64,
    c_b: f64,
    r2_b: f64,
    xmax_fit: f64,
    npts: usize,
}

/// sorted：升序的 E 值。
fn count_ge(sorted: &[f64], x: f64) -> usize {
    sorted.len() - sorted.partition_point(|&e| e < x - 1e-12)
}

fn fit(sorted: &[f64]) -> Fit {
    let n = sorted.len() as f64;
    let (mut xs, mut ya, mut yb, mut ws) = (vec![], vec![], vec![], vec![]);
    let mut x = FIT_X0;
    while x <= X_MAX + 1e-9 {
        let c = count_ge(sorted, x);
        if c < MIN_COUNT {
            break;
        }
        let f = c as f64 / n;
        xs.push(x);
        ya.push(f.ln());
        yb.push((x * f).ln());
        ws.push(c as f64);
        x += X_STEP;
    }
    let (a1, b1, r1) = wls(&xs, &ya, &ws);
    let (a2, b2, r2) = wls(&xs, &yb, &ws);
    Fit {
        lam_a: -b1,
        c_a: a1.exp(),
        r2_a: r1,
        lam_b: -b2,
        c_b: a2.exp(),
        r2_b: r2,
        xmax_fit: *xs.last().unwrap(),
        npts: xs.len(),
    }
}

/// 解 N·C·e^{−λx}/x = 1（x > 1），二分。
fn solve_model_b(n: f64, c: f64, lam: f64) -> f64 {
    let g = |x: f64| (n * c).ln() - lam * x - x.ln();
    let (mut lo, mut hi) = (1.0, 200.0);
    for _ in 0..200 {
        let mid = 0.5 * (lo + hi);
        if g(mid) > 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

fn main() -> std::io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let n: u64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(1_000_000);
    let pmax: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(100_000_000);
    assert!((5..=100_000_000).contains(&pmax));
    let t0 = std::time::Instant::now();

    let rows = build_rows(n);
    let primes = primes_from5(pmax);
    let hits = find_hits(&rows, &primes);
    let nn = n as usize;
    let e = excess_of(&hits, nn);
    println!(
        "坐标 {} 组（R ≤ {}），P = {}，p² | D 命中 {} 个，用时 {:.1}s",
        nn,
        rows.rmax,
        pmax,
        hits.len(),
        t0.elapsed().as_secs_f64()
    );

    // 每组的 (R,S)，按 R 升序（与 idx 同序）
    let mut rs = vec![(0u32, 0u32); nn];
    for r in 1..=rows.rmax {
        let (lo, hi) = (rows.smin[r as usize], rows.smax[r as usize]);
        if lo > hi {
            continue;
        }
        for s in lo..=hi {
            let idx = (rows.offset[r as usize] + (s - lo) as u64) as usize;
            if idx < nn {
                rs[idx] = (r, s);
            }
        }
    }
    let n_of = |t: u32| -> usize {
        if t >= rows.rmax {
            nn
        } else {
            (rows.offset[t as usize + 1] as usize).min(nn)
        }
    };

    let mut ts: Vec<u32> = vec![250, 500, 750, 1000, 1500, 2000, 2500, 3000, 3500, 4000];
    ts.retain(|&t| t < rows.rmax);
    ts.push(rows.rmax);

    // 各 T 的排序样本
    let sorted_of = |t: u32| -> Vec<f64> {
        let mut v = e[..n_of(t)].to_vec();
        v.sort_by(|a, b| a.partial_cmp(b).unwrap());
        v
    };
    let sorted: Vec<Vec<f64>> = ts.iter().map(|&t| sorted_of(t)).collect();

    // 1. F_T(x) 表
    let mut csv = BufWriter::new(File::create("g4_tail_FT.csv")?);
    write!(csv, "x")?;
    for t in &ts {
        write!(csv, ",F_T{t},count_T{t}")?;
    }
    writeln!(csv)?;
    let nx = (X_MAX / X_STEP).round() as usize;
    for k in 0..=nx {
        let x = k as f64 * X_STEP;
        write!(csv, "{x:.2}")?;
        for v in &sorted {
            let c = count_ge(v, x.max(1e-9));
            write!(csv, ",{:.10e},{}", c as f64 / v.len() as f64, c)?;
        }
        writeln!(csv)?;
    }
    csv.flush()?;

    let full = sorted.last().unwrap();
    let nfull = full.len() as f64;
    println!("\n=== F_T(x)，T = {}（N = {}）===", rows.rmax, full.len());
    println!("{:>6} {:>9} {:>12} {:>12}", "x", "计数", "F_T(x)", "e^x·F_T(x)");
    for &x in &[0.001, 1.0, 1.6, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 11.0, 12.0, 13.0, 14.0, 15.0, 16.0, 17.0, 18.0, 19.0] {
        let c = count_ge(full, x);
        let f = c as f64 / nfull;
        println!("{:>6.3} {:>9} {:>12.4e} {:>12.4}", x, c, f, f * x.exp());
    }

    // 2. 拟合
    println!("\n=== 拟合（x ≥ {FIT_X0}，计数 ≥ {MIN_COUNT}）===");
    println!(
        "{:>6} {:>8} | {:>8} {:>9} {:>7} | {:>8} {:>9} {:>7} | {:>6}",
        "T", "N(T)", "λ (a)", "C (a)", "R² (a)", "λ (b)", "C (b)", "R² (b)", "拟合到x"
    );
    let mut fits = vec![];
    for (i, &t) in ts.iter().enumerate() {
        let f = fit(&sorted[i]);
        println!(
            "{:>6} {:>8} | {:>8.4} {:>9.4} {:>7.4} | {:>8.4} {:>9.4} {:>7.4} | {:>6.2}（{}点）",
            t,
            sorted[i].len(),
            f.lam_a,
            f.c_a,
            f.r2_a,
            f.lam_b,
            f.c_b,
            f.r2_b,
            f.xmax_fit,
            f.npts
        );
        fits.push(f);
    }

    println!("\n=== 阈值以上的指数极大似然 λ̂ = 1/mean(E − u | E ≥ u)，T = {} ===", rows.rmax);
    println!("{:>5} {:>8} {:>9} {:>8}", "u", "超过数", "λ̂", "标准误");
    for &u in &[2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 11.0, 12.0] {
        let a = full.partition_point(|&x| x < u);
        let tail = &full[a..];
        if tail.len() < 5 {
            break;
        }
        let m = tail.iter().map(|x| x - u).sum::<f64>() / tail.len() as f64;
        let lam = 1.0 / m;
        println!("{:>5.1} {:>8} {:>9.4} {:>8.4}", u, tail.len(), lam, lam / (tail.len() as f64).sqrt());
    }

    // 3. M(T)
    let fa = fits.last().unwrap();
    println!(
        "\n=== M(T) = max_(R ≤ T) E_P 与预测（λ、C 取 T = {} 的拟合）===",
        rows.rmax
    );
    println!(
        "{:>6} {:>8} | {:>8} {:>12} | {:>11} {:>14} {:>14} | {:>9}",
        "T",
        "N(T)",
        "M(T)",
        "取到处(R,S)",
        "(2/λa)lnT",
        "(lnN+lnC)/λa",
        "模型(b)",
        "M/ln T"
    );
    let mut mcsv = BufWriter::new(File::create("g4_tail_MT.csv")?);
    writeln!(mcsv, "T,N_T,M_T,arg_R,arg_S,two_over_lambda_lnT,pred_a,pred_b,M_over_lnT")?;
    let mut tgrid: Vec<u32> = (1..=((rows.rmax + 99) / 100)).map(|k| (k * 100).min(rows.rmax)).collect();
    tgrid.dedup();
    let (mut best, mut bi, mut j) = (0f64, 0usize, 0usize);
    for &t in &tgrid {
        let nt = n_of(t);
        while j < nt {
            if e[j] > best {
                best = e[j];
                bi = j;
            }
            j += 1;
        }
        let lnt = (t as f64).ln();
        let p2 = 2.0 / fa.lam_a * lnt;
        let pa = ((nt as f64).ln() + fa.c_a.ln()) / fa.lam_a;
        let pb = solve_model_b(nt as f64, fa.c_b, fa.lam_b);
        writeln!(
            mcsv,
            "{t},{nt},{best:.6},{},{},{p2:.6},{pa:.6},{pb:.6},{:.6}",
            rs[bi].0,
            rs[bi].1,
            best / lnt
        )?;
        if t % 500 == 0 || t == rows.rmax || t <= 300 {
            println!(
                "{:>6} {:>8} | {:>8.3} {:>12} | {:>11.3} {:>14.3} {:>14.3} | {:>9.4}",
                t,
                nt,
                best,
                format!("({},{})", rs[bi].0, rs[bi].1),
                p2,
                pa,
                pb,
                best / lnt
            );
        }
    }
    mcsv.flush()?;

    // 4. 最大的若干个 E
    let mut order: Vec<usize> = (0..nn).collect();
    order.sort_by(|&a, &b| e[b].partial_cmp(&e[a]).unwrap());
    println!("\n=== E_P 最大的 15 组 ===");
    for &i in order.iter().take(15) {
        let a = hits.partition_point(|h| (h.idx as usize) < i);
        let f: Vec<String> = hits[a..]
            .iter()
            .take_while(|h| h.idx as usize == i)
            .map(|h| format!("{}^{}", h.p, h.v))
            .collect();
        println!("  (R,S)=({:>4},{:>4})  E={:>8.4}  E/ln R={:>6.3}  {}", rs[i].0, rs[i].1, e[i], e[i] / (rs[i].0 as f64).ln(), f.join("*"));
    }
    println!("\n输出：g4_tail_FT.csv、g4_tail_MT.csv；总用时 {:.1}s", t0.elapsed().as_secs_f64());
    Ok(())
}
