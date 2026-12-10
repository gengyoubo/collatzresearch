//! G3.1 数值（二）：c 模 q 的局部密度，q 取 D = 2^S − 3^R 的素数幂因子。
//!
//! 对应 Lean `G3_1.lean`：串 w 长度 S、R 个奇数步，c 用和 `wRem` 相同的递推
//!   c_{k+1} = 3^{b_k}·c_k + b_k·2^k，
//! 局部—整体原理的随机模型预测 #{w : q ∣ c(w)} ≈ C(S, R)/q。
//! 这里用动态规划精确算出 N_q = #{w : q ∣ c(w)}（状态：已有奇数步数 j、c mod q）。
//!
//! 范围：5 ≤ S ≤ SMAX（≤ 62，计数用 u64 精确），R 在实位锥 3^R < 2^S、10^R ≥ 2^S·3^R
//! （所有元素 ≥ 3 ⇒ 2^S·3^R ≤ 10^R，即 `cycle_min_bound` 取 m = 3）。
//! 对每个 (S, R)：
//!   kind = P：D 的每个素数幂因子 q = p^a（p^a ∥ D）且 q ≤ QMAX；
//!   kind = M：这些小因子的乘积（至少两个因子且 ≤ QMAX），用来检验各素位的独立性；
//!   如果 D 本身 ≤ QMAX，M（或唯一的 P）就是 D 本身，此时 N_D 就是真实解数。
//!
//! 用法：local_dp [SMAX=62] [QMAX=2000000] [输出=local_dp.csv]

use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

#[derive(Clone)]
struct Task {
    s: usize,
    r: usize,
    d: u64,
    q: u64,
    p: u64, // kind = P 时的素数；kind = M 时为 0
    a: u32,
    kind: char,
    full: bool, // q == D
}

fn pow_u128(b: u128, e: usize) -> u128 {
    let mut x = 1u128;
    for _ in 0..e {
        x *= b;
    }
    x
}

fn binom(n: usize, k: usize) -> u64 {
    let mut c: u128 = 1;
    for i in 0..k {
        c = c * (n - i) as u128 / (i + 1) as u128;
    }
    c as u64
}

fn mult_order(g: u64, p: u64) -> u64 {
    let mut x = g % p;
    let mut k = 1;
    while x != 1 {
        x = x * g % p;
        k += 1;
    }
    k
}

/// N_q = #{长度 s、恰有 r 个 1 的串 : q ∣ c}，c 按 wRem 的递推。
fn count_dp(s: usize, r: usize, q: u64) -> u64 {
    let qn = q as usize;
    let mut f = vec![0u64; (r + 1) * qn];
    f[0] = 1; // j = 0, c = 0
    let mut t: u64 = 1 % q; // 2^k mod q
    for k in 0..s {
        // 奇数步：行 j ← 行 j + 置换后的行 j−1（c ↦ 3c + 2^k）。降序处理 j，行 j−1 还是旧值。
        let jhi = (k + 1).min(r);
        let jlo = if r + k + 1 > s { (r + k + 1 - s).max(1) } else { 1 };
        let mut j = jhi;
        while j >= jlo {
            let (lo, hi) = f.split_at_mut(j * qn);
            let src = &lo[(j - 1) * qn..j * qn];
            let dst = &mut hi[..qn];
            let mut v = t as usize;
            for c in 0..qn {
                dst[v] += src[c];
                v += 3;
                if v >= qn {
                    v -= qn;
                    if v >= qn {
                        v -= qn;
                    }
                }
            }
            j -= 1;
        }
        t = t * 2 % q;
    }
    f[r * qn]
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let smax: usize = args.get(1).map(|x| x.parse().unwrap()).unwrap_or(62);
    let qmax: u64 = args.get(2).map(|x| x.parse().unwrap()).unwrap_or(2_000_000);
    let out = args.get(3).cloned().unwrap_or_else(|| "local_dp.csv".to_string());
    assert!(smax <= 62);

    // 小素数表
    let lim = qmax as usize + 1;
    let mut sieve = vec![true; lim + 1];
    sieve[0] = false;
    sieve[1] = false;
    let mut i = 2;
    while i * i <= lim {
        if sieve[i] {
            let mut j = i * i;
            while j <= lim {
                sieve[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    let primes: Vec<u64> = (5..=lim).filter(|&x| sieve[x]).map(|x| x as u64).collect();

    let mut tasks = Vec::new();
    for s in 5..=smax {
        for r in 1..s {
            let p3 = pow_u128(3, r);
            let p2 = 1u128 << s;
            if p3 >= p2 {
                continue;
            }
            // 锥：2^S·3^R ≤ 10^R
            if p2 * p3 > pow_u128(10, r) {
                continue;
            }
            let d = (p2 - p3) as u64;
            let mut rest = d;
            let mut small: Vec<(u64, u32, u64)> = Vec::new();
            for &p in &primes {
                if p > qmax {
                    break;
                }
                if rest % p == 0 {
                    let mut a = 0;
                    let mut q = 1u64;
                    while rest % p == 0 {
                        rest /= p;
                        a += 1;
                        q *= p;
                    }
                    if q <= qmax {
                        small.push((p, a, q));
                    }
                }
                if rest == 1 {
                    break;
                }
            }
            for &(p, a, q) in &small {
                tasks.push(Task { s, r, d, q, p, a, kind: 'P', full: q == d });
            }
            if small.len() >= 2 {
                let m: u128 = small.iter().map(|x| x.2 as u128).product();
                if m <= qmax as u128 {
                    tasks.push(Task { s, r, d, q: m as u64, p: 0, a: 0, kind: 'M', full: m as u64 == d });
                }
            }
        }
    }
    // 大任务先做
    tasks.sort_by_key(|t| std::cmp::Reverse(t.s as u64 * t.r as u64 * t.q));
    eprintln!("任务数 {}", tasks.len());

    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<(Task, u64)>> = Mutex::new(Vec::new());
    let nthreads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    std::thread::scope(|sc| {
        for _ in 0..nthreads {
            sc.spawn(|| loop {
                let idx = next.fetch_add(1, Ordering::Relaxed);
                if idx >= tasks.len() {
                    break;
                }
                let t = tasks[idx].clone();
                let n = count_dp(t.s, t.r, t.q);
                results.lock().unwrap().push((t, n));
            });
        }
    });

    let mut res = results.into_inner().unwrap();
    res.sort_by_key(|(t, _)| (t.s, t.r, t.kind, t.q));
    let mut w = BufWriter::new(File::create(&out).unwrap());
    writeln!(w, "S,R,D,kind,q,p,a,full,N,C,ord2,ord3").unwrap();
    for (t, n) in &res {
        let (o2, o3) = if t.kind == 'P' { (mult_order(2, t.p), mult_order(3, t.p)) } else { (0, 0) };
        writeln!(
            w,
            "{},{},{},{},{},{},{},{},{},{},{},{}",
            t.s, t.r, t.d, t.kind, t.q, t.p, t.a, t.full as u8, n, binom(t.s, t.r), o2, o3
        )
        .unwrap();
    }
    eprintln!("写入 {}（{} 行）", out, res.len());
}
