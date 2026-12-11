// k 段上升界的精确值（暴力）。
//
// 对奇数 n，记 n + 1 = 2^{k₀}·a（a 奇），连续 k₀ 个奇数步后到 3^{k₀}a − 1（偶），
// 再 ℓ₀ = v₂(3^{k₀}a − 1) ≥ 1 次减半到下一个奇数 n₁，如此得到上升长度 k₀, k₁, k₂, …
// （与 collatz-m-cycles-101-lean 的两段上升界同一定义：3^{k₀}a + 2^ℓ = 2^{ℓ+k₁}a' + 1。）
//   M_k(N) = max { k₀ + … + k_{k−1} : n 奇，n < 2^N }。
// 一次遍历所有奇数 n < 2^NMAX，按 n 的位长记录最大值，再取前缀最大。
//
// 用法：krise [nmax=32] [kmax=8]

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;

const KMAX: usize = 16;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let nmax: u32 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(32);
    let kmax: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(8);
    assert!(nmax <= 40 && kmax <= KMAX);
    let pow3: Vec<u128> = (0..80).map(|e| 3u128.pow(e)).collect();
    let threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(4);
    // best[bitlen][k] = (max sum, witness n)
    let best = Mutex::new(vec![[(0u32, 0u64); KMAX]; nmax as usize + 1]);
    let chunk: u64 = 1 << 20;
    let total_odd: u64 = 1u64 << (nmax - 1); // odd n = 2i+1, i < 2^{nmax-1}
    let next = AtomicU64::new(0);
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut loc = vec![[(0u32, 0u64); KMAX]; nmax as usize + 1];
                loop {
                    let start = next.fetch_add(chunk, Ordering::Relaxed);
                    if start >= total_odd {
                        break;
                    }
                    let end = (start + chunk).min(total_odd);
                    for i in start..end {
                        let n0 = 2 * i + 1;
                        let bl = 64 - n0.leading_zeros() as usize;
                        let row = &mut loc[bl];
                        let mut n: u128 = n0 as u128;
                        let mut sum: u32 = 0;
                        for k in 0..kmax {
                            let ki = (n + 1).trailing_zeros();
                            let a = (n + 1) >> ki;
                            let y = pow3[ki as usize] * a - 1;
                            let l = y.trailing_zeros();
                            n = y >> l;
                            sum += ki;
                            if sum > row[k].0 {
                                row[k] = (sum, n0);
                            }
                        }
                    }
                }
                let mut g = best.lock().unwrap();
                for b in 0..=nmax as usize {
                    for k in 0..kmax {
                        if loc[b][k].0 > g[b][k].0 {
                            g[b][k] = loc[b][k];
                        }
                    }
                }
            });
        }
    });
    let mut b = best.into_inner().unwrap();
    // 前缀最大：M_k(N) = max over bitlen ≤ N
    for bl in 1..=nmax as usize {
        for k in 0..kmax {
            if b[bl - 1][k].0 > b[bl][k].0 {
                b[bl][k] = b[bl - 1][k];
            }
        }
    }
    print!("N");
    for k in 1..=kmax {
        print!(",M{}", k);
    }
    for k in 2..=4.min(kmax) {
        print!(",wit{}", k);
    }
    println!();
    for n in 2..=nmax as usize {
        print!("{}", n);
        for k in 0..kmax {
            print!(",{}", b[n][k].0);
        }
        for k in 1..4.min(kmax) {
            print!(",{}", b[n][k].1);
        }
        println!();
    }
}
