//! 闭合奇偶串里"真循环"的结构特征（README 第 24 节，实验二）。
//!
//! 每个长度 S、含 R 个 1 的本原串 w（按旋转取代表）给出一个有理循环 x_i = c_i / D，
//! D = 2^S − 3^R > 0。它是某个 3x+q 映射的整数循环，当且仅当 q 是 D / gcd(c, D) 的倍数；
//! 所以 q = D / gcd(c, D) 越小，这个串越"接近"Collatz 的整数循环（q = 1 就是 Collatz 循环）。
//! 对每个串计算：
//!   G      = gcd(c, D)（旋转不变）
//!   disc   = max_t − min_t (#1 in w[0,t) − t·R/S)，离机械词多远（机械词 < 1）
//!   H      = log2(max c_i / min c_i)，有理循环的高度范围
//!   kappa  = 奇数点上 m/x 的平均（第 23 节的量），m = 循环最小值
//!   tight  = 3·m·Λ/R（最小值相对块不等式上界 m < R/(3Λ) 的位置）
//!   blocks = 循环里连续 1 段的个数
//! 按 log G / log D 分组（≥ 0.5、≥ 0.75、全部）比较平均值；与尺度无关，D 很小时也不偏。
//! 旋转用恒等式 2c' = 3^{b0}·c + b0·D（AffineGcd.rot_identity），并检查整除与绕回。
//! 运行：cycle_features Smin Smax > out.csv（每个 S 取最接近 log2 3 的两个 R）

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[derive(Default, Clone)]
struct Acc {
    n: f64,
    disc: f64,
    h: f64,
    kappa: f64,
    tight: f64,
    blocks: f64,
    mech: f64, // disc < 1
    lowdisc: f64, // disc < 2
}

impl Acc {
    fn add(&mut self, disc: f64, h: f64, kappa: f64, tight: f64, blocks: f64) {
        self.n += 1.0;
        self.disc += disc;
        self.h += h;
        self.kappa += kappa;
        self.tight += tight;
        self.blocks += blocks;
        if disc < 1.0 { self.mech += 1.0; }
        if disc < 2.0 { self.lowdisc += 1.0; }
    }
    fn row(&self) -> String {
        if self.n == 0.0 {
            return ",0,,,,,,,".to_string();
        }
        let n = self.n;
        format!(",{},{:.4},{:.4},{:.5},{:.5},{:.4},{:.4},{:.4}", n as u64, self.disc / n, self.h / n,
            self.kappa / n, self.tight / n, self.blocks / n, self.mech / n, self.lowdisc / n)
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let smin: u32 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(10);
    let smax: u32 = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(24);
    let log23 = 3f64.ln() / 2f64.ln();
    println!("S,R,D,Lambda,group,n,disc,H,kappa,tight,blocks,frac_mech,frac_disc_lt2");
    for s in smin..=smax {
        let rmax = ((s as f64) / log23).floor() as u32; // 3^R < 2^S
        for r in [rmax, rmax - 1] {
            if r < 2 { continue; }
            let d: u128 = (1u128 << s) - 3u128.pow(r);
            let lam = (s as f64) * 2f64.ln() - (r as f64) * 3f64.ln();
            let mask: u64 = (1u64 << s) - 1;
            let (mut all, mut q4, mut q2) = (Acc::default(), Acc::default(), Acc::default());
            let mut w: u64 = (1u64 << r) - 1;
            while w <= mask {
                // 旋转代表：w 在所有旋转里最小，且本原
                let mut canon = true;
                let mut rot = w;
                for _ in 1..s {
                    rot = (rot >> 1) | ((rot & 1) << (s - 1));
                    if rot <= w { canon = false; break; }
                }
                if canon {
                    // c for rotation 0
                    let mut c: u128 = 0;
                    for i in 0..s {
                        if (w >> i) & 1 == 1 { c = 3 * c + (1u128 << i); }
                    }
                    let g = gcd(c, d);
                    // all rotations
                    let mut cs: Vec<(u128, bool)> = Vec::with_capacity(s as usize);
                    let mut cur = c;
                    let mut ww = w;
                    for _ in 0..s {
                        let b = ww & 1 == 1;
                        cs.push((cur, b));
                        let num = if b { 3 * cur + d } else { cur };
                        assert!(num % 2 == 0);
                        cur = num / 2;
                        ww = (ww >> 1) | ((ww & 1) << (s - 1));
                    }
                    assert_eq!(cur, c);
                    let cmin = cs.iter().map(|x| x.0).min().unwrap() as f64;
                    let cmax = cs.iter().map(|x| x.0).max().unwrap() as f64;
                    let mut ks = 0.0;
                    for &(ci, b) in &cs {
                        if b { ks += cmin / (ci as f64); }
                    }
                    let kappa = ks / (r as f64);
                    let tight = 3.0 * (cmin / d as f64) * lam / (r as f64);
                    // discrepancy
                    let (mut lo, mut hi, mut ones) = (0f64, 0f64, 0u32);
                    for t in 0..s {
                        ones += ((w >> t) & 1) as u32;
                        let v = ones as f64 - ((t + 1) as f64) * (r as f64) / (s as f64);
                        if v < lo { lo = v; }
                        if v > hi { hi = v; }
                    }
                    let disc = hi - lo;
                    let mut blocks = 0u32;
                    for t in 0..s {
                        let cur_b = (w >> t) & 1;
                        let prev_b = (w >> ((t + s - 1) % s)) & 1;
                        if cur_b == 1 && prev_b == 0 { blocks += 1; }
                    }
                    let h = (cmax / cmin).log2();
                    all.add(disc, h, kappa, tight, blocks as f64);
                    let rel = (g as f64).ln() / (d as f64).ln();
                    if rel >= 0.5 { q4.add(disc, h, kappa, tight, blocks as f64); }
                    if rel >= 0.75 { q2.add(disc, h, kappa, tight, blocks as f64); }
                }
                // Gosper
                let u = w & w.wrapping_neg();
                let v = w + u;
                w = v + (((v ^ w) / u) >> 2);
            }
            for (name, a) in [("all", &all), ("G>=D^0.5", &q4), ("G>=D^0.75", &q2)] {
                println!("{},{},{},{:.6}{}", s, r, d, lam, format!(",{}{}", name, a.row()));
            }
            eprintln!("S={} R={} done ({} necklaces)", s, r, all.n);
        }
    }
}
