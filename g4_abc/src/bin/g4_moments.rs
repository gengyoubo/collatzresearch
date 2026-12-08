//! 矩 Z_t(T) = (1/N(T))·Σ_{R ≤ T} (D / rad D)^t = (1/N(T))·Σ e^{t·E(D)}，D = 2^S − 3^R。
//!
//! 经验值：E 取 E_P（p ≤ P 且 p² | D 的部分，筛法同 g4_abc），t ∈ {0.1, 0.25, 0.5, 0.75, 1, 1.25}。
//!
//! 局部密度模型（各素数独立）：对 (R,S) 均匀分布，p^k | D 的概率是 1/|⟨2,3⟩ mod p^k|。
//!   ⟨2,3⟩ 是循环群的子群，|⟨2,3⟩ mod p| = h(p) = lcm(ord_p 2, ord_p 3)，
//!   一般 |⟨2,3⟩ mod p^k| = h(p)·p^{k−1}（2、3 同时是 p 的 Wieferich 型例外时才不同）。
//!   于是 E[p^{t(v_p − 1)^+}] = 1 + (1 − p^{−t})·p^{t−1} / (h(p)·(1 − p^{t−1}))，t < 1 时有限，
//!   Z_t^model = Π_{5 ≤ p ≤ P} 上式。t ≥ 1 时每个因子都是 +∞，Z_t 随 T 无界增长。
//!   对照“随机整数”模型：h(p) 换成 p（即 P(p | n) = 1/p）。
//! D 模型只对 p ≤ PM = 10^7 精确算 h(p)，(PM, P] 用随机整数因子代替（影响很小）。
//!
//! 用法：g4_moments [N=1000000] [P=100000000]

use std::fs::File;
use std::io::{BufWriter, Write};

use g4_abc::*;

const TS: [f64; 6] = [0.1, 0.25, 0.5, 0.75, 1.0, 1.25];
const PM: usize = 10_000_000;

fn pow_mod(mut a: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u64;
    a %= m;
    while e > 0 {
        if e & 1 == 1 {
            r = r * a % m;
        }
        a = a * a % m;
        e >>= 1;
    }
    r
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// ord_p(a)，pf 为 p − 1 的不同素因子。
fn order(a: u64, p: u64, pf: &[u64]) -> u64 {
    let mut n = p - 1;
    for &q in pf {
        while n % q == 0 && pow_mod(a, n / q, p) == 1 {
            n /= q;
        }
    }
    n
}

/// 局部因子 E[p^{t(v−1)^+}]，P(p | D) = 1/h。t ≥ 1 时返回 +∞。
fn local(p: f64, h: f64, t: f64) -> f64 {
    if t >= 1.0 {
        return f64::INFINITY;
    }
    let u = p.powf(t - 1.0);
    1.0 + (1.0 - p.powf(-t)) * u / (h * (1.0 - u))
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

    // ---------- 模型 ----------
    let pm = PM.min(pmax);
    let mut spf = vec![0u32; pm + 1];
    for i in 2..=pm {
        if spf[i] == 0 {
            let mut j = i;
            while j <= pm {
                if spf[j] == 0 {
                    spf[j] = i as u32;
                }
                j += i;
            }
        }
    }
    let mut log_d = [0f64; TS.len()]; // D 模型 ln Π
    let mut log_r = [0f64; TS.len()]; // 随机整数模型 ln Π
    let (mut idx_sum, mut idx_cnt, mut pd_sum) = (0f64, 0usize, 0f64);
    for &p32 in &primes {
        let p = p32 as u64;
        let pf = p as f64;
        let h = if (p as usize) <= pm {
            let mut m = p - 1;
            let mut fs = vec![];
            while m > 1 {
                let q = spf[m as usize] as u64;
                fs.push(q);
                while m % q == 0 {
                    m /= q;
                }
            }
            let (o2, o3) = (order(2, p, &fs), order(3, p, &fs));
            let h = o2 / gcd(o2, o3) * o3;
            idx_sum += ((p - 1) / h) as f64;
            idx_cnt += 1;
            pd_sum += 1.0 / (pf * h as f64); // Σ P(p² | D)
            h as f64
        } else {
            pd_sum += 1.0 / (pf * pf);
            pf
        };
        for (k, &t) in TS.iter().enumerate() {
            if t < 1.0 {
                log_d[k] += local(pf, h, t).ln();
                log_r[k] += local(pf, pf, t).ln();
            }
        }
    }
    println!(
        "D 模型：p ≤ {} 的平均指数 (p−1)/h = {:.4}；预测 p² | D 命中数 N·Σ 1/(p·h) = {:.0}（实测 {}）",
        pm,
        idx_sum / idx_cnt as f64,
        nn as f64 * pd_sum,
        hits.len()
    );

    // ---------- 经验 Z_t(T) ----------
    let n_of = |t: u32| -> usize {
        if t >= rows.rmax {
            nn
        } else {
            (rows.offset[t as usize + 1] as usize).min(nn)
        }
    };
    let mut tgrid: Vec<u32> = (1..=((rows.rmax + 99) / 100)).map(|k| (k * 100).min(rows.rmax)).collect();
    tgrid.dedup();
    let mut sum = [0f64; TS.len()];
    let mut mx = [0f64; TS.len()];
    let mut j = 0usize;
    let mut table: Vec<(u32, usize, [f64; TS.len()], [f64; TS.len()])> = vec![];
    for &t in &tgrid {
        let nt = n_of(t);
        while j < nt {
            for (k, &tt) in TS.iter().enumerate() {
                let w = (tt * e[j]).exp();
                sum[k] += w;
                if w > mx[k] {
                    mx[k] = w;
                }
            }
            j += 1;
        }
        let mut z = [0f64; TS.len()];
        let mut share = [0f64; TS.len()];
        for k in 0..TS.len() {
            z[k] = sum[k] / nt as f64;
            share[k] = mx[k] / sum[k];
        }
        table.push((t, nt, z, share));
    }

    let mut csv = BufWriter::new(File::create("g4_moments.csv")?);
    write!(csv, "T,N_T")?;
    for t in TS {
        write!(csv, ",Z_{t},maxshare_{t}")?;
    }
    writeln!(csv)?;
    for (t, nt, z, s) in &table {
        write!(csv, "{t},{nt}")?;
        for k in 0..TS.len() {
            write!(csv, ",{:.10},{:.6}", z[k], s[k])?;
        }
        writeln!(csv)?;
    }
    write!(csv, "model_D,")?;
    for k in 0..TS.len() {
        write!(csv, ",{:.10},", log_d[k].exp())?;
    }
    writeln!(csv)?;
    write!(csv, "model_random,")?;
    for k in 0..TS.len() {
        write!(csv, ",{:.10},", log_r[k].exp())?;
    }
    writeln!(csv)?;
    csv.flush()?;

    println!("\n=== Z_t(T) ===");
    print!("{:>6} {:>8} |", "T", "N(T)");
    for t in TS {
        print!(" {:>10}", format!("t={t}"));
    }
    println!();
    let show = [100u32, 250, 500, 750, 1000, 1500, 2000, 2500, 3000, 3500, 4000, 4500];
    for (t, nt, z, _) in &table {
        if show.contains(t) || *t == rows.rmax {
            print!("{:>6} {:>8} |", t, nt);
            for k in 0..TS.len() {
                print!(" {:>10.5}", z[k]);
            }
            println!();
        }
    }
    print!("{:>15} |", "D 模型");
    for k in 0..TS.len() {
        if TS[k] < 1.0 {
            print!(" {:>10.5}", log_d[k].exp());
        } else {
            print!(" {:>10}", "∞");
        }
    }
    println!();
    print!("{:>15} |", "随机整数模型");
    for k in 0..TS.len() {
        if TS[k] < 1.0 {
            print!(" {:>10.5}", log_r[k].exp());
        } else {
            print!(" {:>10}", "∞");
        }
    }
    println!();

    println!("\n=== 最大单项占总和的比例 max e^(tE) / Σ e^(tE) ===");
    print!("{:>6} |", "T");
    for t in TS {
        print!(" {:>10}", format!("t={t}"));
    }
    println!();
    for (t, _, _, s) in &table {
        if show.contains(t) || *t == rows.rmax {
            print!("{:>6} |", t);
            for k in 0..TS.len() {
                print!(" {:>10.5}", s[k]);
            }
            println!();
        }
    }

    // t ≥ 1 的增长率：ln Z_t 对 ln T 的斜率（后半段）
    println!("\n=== ln Z_t(T) 对 ln T 的斜率（T ≥ 1000 的最小二乘）===");
    for (k, &tt) in TS.iter().enumerate() {
        let pts: Vec<(f64, f64)> = table
            .iter()
            .filter(|x| x.0 >= 1000)
            .map(|x| ((x.0 as f64).ln(), x.2[k].ln()))
            .collect();
        let m = pts.len() as f64;
        let (mx_, my_) = (pts.iter().map(|p| p.0).sum::<f64>() / m, pts.iter().map(|p| p.1).sum::<f64>() / m);
        let b = pts.iter().map(|p| (p.0 - mx_) * (p.1 - my_)).sum::<f64>()
            / pts.iter().map(|p| (p.0 - mx_).powi(2)).sum::<f64>();
        println!("  t={:<5} 斜率 {:>8.4}", tt, b);
    }
    println!("\n输出：g4_moments.csv；总用时 {:.1}s", t0.elapsed().as_secs_f64());
    Ok(())
}
