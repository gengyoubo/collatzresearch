// 单调格路型 gcd 实验。
//
// 对每个 (S, R)（2^S > 3^R），枚举全部长度 S、含 R 个 1 的奇偶串 w（第 i 位为 1 表示第 i 步是奇数步），
//     c(w) = Σ_j 2^{k_j} 3^{R−1−j}（k_j 是第 j 个 1 的位置），D = 2^S − 3^R，G(w) = gcd(c, D)。
// n = c/D 是这个串的有理循环点；D | c ⇔ 整数循环。统计：
//   1. G 的最大值，以及 log G / log D；与"c 为模 D 的均匀随机数"模型比较；
//   2. G ≥ √D 的比例（单调串 / 非单调对照 / 随机模型）；
//   3. 每个质因子 p | D：#{w : p | c}·p / N（随机模型下 ≈ 1）；
//   （周期串 w = u^t 被剔除：c(w) = c(u)·D(w)/D(u)，G 自动 ≥ D(w)/D(u)，其循环归结为更短的循环。）
//   4. 旋转差判据（GcdBound.lean）：G 整除所有旋转差 c_i − c_0，所以 G ≤ Δ' := 去掉 2、3 因子的 gcd_i |c_i − c_0|；
//      Δ' < D 时这个串被判据直接排除。抽样统计被排除的比例。
// 非单调对照：同样 R 项 2^{k_j} 3^{R−1−j}，但 k_j 独立均匀取自 [0, S)（不要求递增）。
//
// 用法：gcd_monotone [s_min=8] [s_max=28] [dr=2]   （R 取 Rmax, Rmax−1, …，共 dr 个）

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn strip23(mut x: u128) -> u128 {
    if x == 0 {
        return 0;
    }
    while x % 2 == 0 {
        x /= 2;
    }
    while x % 3 == 0 {
        x /= 3;
    }
    x
}

fn factor(mut n: u128) -> Vec<(u128, u32)> {
    let mut f = Vec::new();
    let mut p: u128 = 2;
    while p * p <= n {
        if n % p == 0 {
            let mut e = 0;
            while n % p == 0 {
                n /= p;
                e += 1;
            }
            f.push((p, e));
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if n > 1 {
        f.push((n, 1));
    }
    f
}

fn divisors(f: &[(u128, u32)]) -> Vec<u128> {
    let mut d = vec![1u128];
    for &(p, e) in f {
        let cur = d.clone();
        let mut pk = 1u128;
        for _ in 0..e {
            pk *= p;
            for &x in &cur {
                d.push(x * pk);
            }
        }
    }
    d.sort();
    d
}

fn phi(n: u128) -> u128 {
    let mut r = n;
    for (p, _) in factor(n) {
        r = r / p * (p - 1);
    }
    r
}

fn binom(n: u64, k: u64) -> u128 {
    let mut r: u128 = 1;
    for i in 0..k {
        r = r * (n - i) as u128 / (i + 1) as u128;
    }
    r
}

#[derive(Default, Clone)]
struct Stats {
    n: u64,
    periodic: u64,
    rot_exact: u64,       // Δ' = G
    cycles: u64,
    max_g: u128,
    big: u64,             // G² ≥ D
    prime_hits: Vec<u64>, // p | c
    rot_n: u64,
    rot_excl: u64,        // Δ' < D
    rot_min: f64,         // min log Δ' / log D
}

impl Stats {
    fn new(np: usize) -> Self {
        Stats { prime_hits: vec![0; np], rot_min: f64::INFINITY, ..Default::default() }
    }
    fn merge(&mut self, o: &Stats) {
        self.n += o.n;
        self.periodic += o.periodic;
        self.rot_exact += o.rot_exact;
        self.cycles += o.cycles;
        self.max_g = self.max_g.max(o.max_g);
        self.big += o.big;
        for (a, b) in self.prime_hits.iter_mut().zip(&o.prime_hits) {
            *a += b;
        }
        self.rot_n += o.rot_n;
        self.rot_excl += o.rot_excl;
        self.rot_min = self.rot_min.min(o.rot_min);
    }
    fn record(&mut self, c: u128, d: u128, primes: &[u128]) {
        self.n += 1;
        let r = c % d;
        let g = if r == 0 { d } else { gcd(d, r) };
        if g == d {
            self.cycles += 1;
        }
        if g > self.max_g {
            self.max_g = g;
        }
        if g * g >= d {
            self.big += 1;
        }
        for (h, &p) in self.prime_hits.iter_mut().zip(primes) {
            if c % p == 0 {
                *h += 1;
            }
        }
    }
}

/// c(w) for the bitmask w of length s (bit i = step i odd).
#[inline]
fn c_of(mask: u64, r: u32, pow3: &[u128]) -> u128 {
    let mut c: u128 = 0;
    let mut m = mask;
    let mut j = 0u32;
    while m != 0 {
        let k = m.trailing_zeros();
        c += (1u128 << k) * pow3[(r - 1 - j) as usize];
        j += 1;
        m &= m - 1;
    }
    c
}

/// 旋转：2 c' = 3^{b0} c + b0 D（AffineGcd.rot_identity）。返回 Δ = gcd_i |c_i − c_0|。
fn rotation_gcd(mask: u64, s: u32, c0: u128, d: u128) -> u128 {
    let mut cur = c0;
    let mut g: u128 = 0;
    for i in 0..s {
        let b = (mask >> i) & 1;
        let num = if b == 1 { 3 * cur + d } else { cur };
        debug_assert!(num % 2 == 0);
        cur = num / 2;
        let diff = if cur > c0 { cur - c0 } else { c0 - cur };
        g = gcd(g, diff);
    }
    assert_eq!(cur, c0, "rotation did not close");
    g
}

fn is_periodic(mask: u64, s: u32) -> bool {
    let full = (1u64 << s) - 1;
    for e in 1..s {
        if s % e == 0 && (((mask >> e) | (mask << (s - e))) & full) == mask {
            return true;
        }
    }
    false
}

fn direct_c_rot(mask: u64, s: u32, r: u32, i: u32, pow3: &[u128]) -> u128 {
    let full = (1u64 << s) - 1;
    let rot = ((mask >> i) | (mask << (s - i))) & full;
    c_of(rot, r, pow3)
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

struct Row { s: u32, r: u32, n: u64, d: u128, mono_big: u64, ctrl_big_frac: f64, model_big: f64,
    mono_cyc: u64, mono_logmax: f64, model_logmax: f64, ctrl_logmax: f64, big_hits: f64, big_exp: f64 }

fn run(s: u32, r: u32, threads: usize) -> Row {
    let t0 = Instant::now();
    let d: u128 = (1u128 << s) - 3u128.pow(r);
    let pow3: Vec<u128> = (0..=r).map(|e| 3u128.pow(e)).collect();
    let fac = factor(d);
    let primes: Vec<u128> = fac.iter().map(|&(p, _)| p).take(8).collect();
    let n_total = binom(s as u64, r as u64);

    // 自检：旋转恒等式与直接计算一致（小 S）。
    if s <= 16 {
        let mut rng = Rng(12345 + s as u64);
        for _ in 0..200 {
            let mut mask = 0u64;
            while mask.count_ones() < r {
                mask |= 1 << (rng.next() % s as u64);
            }
            let c0 = c_of(mask, r, &pow3);
            let mut cur = c0;
            for i in 0..s {
                let b = (mask >> i) & 1;
                cur = if b == 1 { (3 * cur + d) / 2 } else { cur / 2 };
                assert_eq!(cur, direct_c_rot(mask, s, r, (i + 1) % s, &pow3));
            }
        }
    }

    // 单调串：按高 t 位分块，低位用 Gosper 枚举。
    let t = (s / 2).min(10);
    let low = s - t;
    let next = AtomicUsize::new(0);
    let total = Mutex::new(Stats::new(primes.len()));
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut st = Stats::new(primes.len());
                let mut sample = 0u64;
                loop {
                    let p = next.fetch_add(1, Ordering::Relaxed);
                    if p >= (1usize << t) {
                        break;
                    }
                    let pc = (p as u64).count_ones();
                    if pc > r || r - pc > low {
                        continue;
                    }
                    let k = r - pc;
                    let hi = (p as u64) << low;
                    let lim = 1u64 << low;
                    let mut m: u64 = if k == 0 { 0 } else { (1u64 << k) - 1 };
                    loop {
                        let mask = hi | m;
                        if is_periodic(mask, s) {
                            st.periodic += 1;
                        } else {
                        let c = c_of(mask, r, &pow3);
                        st.record(c, d, &primes);
                        sample += 1;
                        if sample % 16 == 0 {
                            let g = rotation_gcd(mask, s, c, d);
                            let dp = strip23(g);
                            st.rot_n += 1;
                            let rr = c % d;
                            let gg = if rr == 0 { d } else { gcd(d, rr) };
                            assert!(g == 0 || g % gg == 0, "G must divide rotation differences");
                            if dp == gg {
                                st.rot_exact += 1;
                            }
                            if dp > 0 {
                                if dp < d {
                                    st.rot_excl += 1;
                                }
                                let lr = (dp as f64).ln() / (d as f64).ln();
                                if lr < st.rot_min {
                                    st.rot_min = lr;
                                }
                            }
                        }
                        }
                        if k == 0 {
                            break;
                        }
                        // Gosper
                        let u = m & m.wrapping_neg();
                        let v = m + u;
                        if v >= lim {
                            break;
                        }
                        m = v + (((v ^ m) / u) >> 2);
                        if m >= lim {
                            break;
                        }
                    }
                }
                total.lock().unwrap().merge(&st);
            });
        }
    });
    let mono = total.into_inner().unwrap();
    assert_eq!((mono.n + mono.periodic) as u128, n_total, "enumeration count mismatch");
    let n_ap = mono.n as u128;

    // 非单调对照：样本数 = min(N, 2·10^7)。
    let m_ctrl = (n_total as u64).min(20_000_000);
    let per = m_ctrl / threads as u64 + 1;
    let ctrl = Mutex::new(Stats::new(primes.len()));
    std::thread::scope(|sc| {
        for th in 0..threads {
            let pow3 = &pow3;
            let primes = &primes;
            let ctrl = &ctrl;
            sc.spawn(move || {
                let mut st = Stats::new(primes.len());
                let mut rng = Rng(0x9E3779B97F4A7C15 ^ ((th as u64 + 1) * 0x1234567) ^ s as u64);
                for _ in 0..per {
                    let mut c: u128 = 0;
                    for j in 0..r {
                        let k = rng.next() % s as u64;
                        c += (1u128 << k) * pow3[(r - 1 - j) as usize];
                    }
                    st.record(c, d, primes);
                }
                ctrl.lock().unwrap().merge(&st);
            });
        }
    });
    let ctrl = ctrl.into_inner().unwrap();

    // 随机模型：c 均匀取模 D 时 P(G = g) = φ(D/g)/D。
    let divs = divisors(&fac);
    let p_big: f64 = divs.iter().filter(|&&g| g * g >= d).map(|&g| phi(d / g) as f64 / d as f64).sum();
    let model_max = *divs.iter().filter(|&&g| g <= n_ap).max().unwrap();

    let ld = (d as f64).ln();
    let fs: Vec<String> = fac.iter().map(|&(p, e)| if e == 1 { format!("{}", p) } else { format!("{}^{}", p, e) }).collect();
    println!(
        "S={:2} R={:2} N={:>11} (aperiodic {}) D={:>13} = {}",
        s, r, n_total, n_ap, d, fs.join("·")
    );
    println!(
        "   cycles(G=D): mono {} (N/D={:.3e})   ctrl {} / {} (exp {:.3e})",
        mono.cycles, n_ap as f64 / d as f64, ctrl.cycles, ctrl.n, ctrl.n as f64 / d as f64
    );
    println!(
        "   max G: mono {} (log_D {:.3})   ctrl {} (log_D {:.3})   model≈{} (log_D {:.3})",
        mono.max_g, (mono.max_g as f64).ln() / ld, ctrl.max_g, (ctrl.max_g as f64).ln() / ld,
        model_max, (model_max as f64).ln() / ld
    );
    println!(
        "   P(G≥√D): mono {:.3e}   ctrl {:.3e}   model {:.3e}",
        mono.big as f64 / mono.n as f64, ctrl.big as f64 / ctrl.n as f64, p_big
    );
    let ratios: Vec<String> = primes.iter().zip(mono.prime_hits.iter().zip(&ctrl.prime_hits))
        .map(|(&p, (&a, &b))| format!("{}:{:.3}/{:.3}", p,
            a as f64 * p as f64 / mono.n as f64, b as f64 * p as f64 / ctrl.n as f64))
        .collect();
    println!("   p | c, ratio·p (mono/ctrl): {}", ratios.join("  "));
    println!(
        "   rotation criterion: Δ'<D {:.4}, Δ'=G {:.4} of {} sampled (min log_D Δ' = {:.3})   [{:.1?}]",
        mono.rot_excl as f64 / mono.rot_n.max(1) as f64, mono.rot_exact as f64 / mono.rot_n.max(1) as f64,
        mono.rot_n, mono.rot_min, t0.elapsed()
    );
    // 大质因子（p > √N）上的命中：观测 vs 期望 N/p
    let mut big_hits = 0.0; let mut big_exp = 0.0;
    for (&p, &h) in primes.iter().zip(&mono.prime_hits) {
        if (p as f64) * (p as f64) > mono.n as f64 {
            big_hits += h as f64; big_exp += mono.n as f64 / p as f64;
        }
    }
    Row { s, r, n: mono.n, d, mono_big: mono.big, ctrl_big_frac: ctrl.big as f64 / ctrl.n as f64,
        model_big: p_big, mono_cyc: mono.cycles,
        mono_logmax: (mono.max_g as f64).ln() / ld, model_logmax: (model_max as f64).ln() / ld,
        ctrl_logmax: (ctrl.max_g as f64).ln() / ld, big_hits, big_exp }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arg = |i: usize, dflt: u32| args.get(i).map(|x| x.parse::<u32>().unwrap()).unwrap_or(dflt);
    let s_min = arg(1, 8);
    let s_max = arg(2, 28);
    let dr = arg(3, 2);
    let threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(4);
    println!("monotone-lattice gcd experiment, threads = {}", threads);
    let mut rows = Vec::new();
    for s in s_min..=s_max {
        // Rmax = 最大的 R 使 3^R < 2^S
        let mut rmax = 0u32;
        while 3u128.pow(rmax + 1) < (1u128 << s) {
            rmax += 1;
        }
        for k in 0..dr {
            if rmax < 1 + k {
                break;
            }
            rows.push(run(s, rmax - k, threads));
        }
    }
    // 汇总
    let mut csv = String::from("S,R,N_aperiodic,D,mono_cycles,mono_big,model_big_exp,ctrl_big_frac,mono_logD_maxG,model_logD_maxG,ctrl_logD_maxG,bigprime_hits,bigprime_exp\n");
    let (mut ob, mut eb, mut cb, mut oc, mut ec, mut bh, mut be) = (0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0);
    let (mut below, mut cnt) = (0, 0);
    for w in &rows {
        csv += &format!("{},{},{},{},{},{},{:.4},{:.6e},{:.4},{:.4},{:.4},{},{:.4}\n", w.s, w.r, w.n, w.d, w.mono_cyc,
            w.mono_big, w.model_big * w.n as f64, w.ctrl_big_frac, w.mono_logmax, w.model_logmax, w.ctrl_logmax, w.big_hits, w.big_exp);
        ob += w.mono_big as f64; eb += w.model_big * w.n as f64; cb += w.ctrl_big_frac * w.n as f64;
        oc += w.mono_cyc as f64; ec += w.n as f64 / w.d as f64;
        bh += w.big_hits; be += w.big_exp;
        cnt += 1; if w.mono_logmax < w.model_logmax - 1e-9 { below += 1; }
    }
    std::fs::write("summary.csv", csv).unwrap();
    println!("\n===== 汇总（只计非周期串）=====");
    println!("G ≥ √D 的串数：单调 {:.0}  随机模型期望 {:.1}  非单调对照(按比例) {:.1}", ob, eb, cb);
    println!("整数循环 G = D：单调 {:.0}  期望 Σ N/D = {:.2}", oc, ec);
    println!("大质因子 p > √N 上 p | c 的命中：单调 {:.0}  期望 {:.2}", bh, be);
    println!("max G 低于随机模型预测的 (S,R)：{} / {}", below, cnt);
}
