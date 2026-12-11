// 循环筛：不带任何自由参数，只用循环本身的必要条件。
//
// 若 n < X0 都到 1，则非平凡循环的每个元素 x_i ≥ X0，块不等式（Hercher Thm 16）给出
//     3^R < 2^S ≤ 3^R ∏(1 + 1/(3 x_i))
// 取对数：
//     0 < S − R·log₂3 ≤ Σ log₂(1 + 1/(3 x_i)) ≤ R / (3·X0·ln 2).
// 在 10^(10^n) ≤ R < 10^(10^(n+1))（n = 0 时从 R = 1 起）中筛出满足此条件的 (S, R)。
//
// 用法：r_sieve [max_n=1] [start_n=0] [list=1] [x0_exp=71]
//   list   每个尺度列出的候选个数上限（默认 1：只找第一个合格的 (S, R)）
//   x0_exp 验证界 X0 = 2^x0_exp（Bařina 2025：2^71）
//
// 精度：log₂3 与 ln 2 用 atanh 级数严格夹逼。计数用欧几里得式 floor_sum，是候选数的严格上界；
// 单个 R 的候选再逐一严格验证（精度不足时加倍重来）。

use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::time::Instant;

/// 2^P·atanh(1/n) 的严格上下界（n ≥ 3）。
fn atanh_fixed(n: u32, p: u64) -> (BigInt, BigInt) {
    let n2 = BigInt::from(n) * BigInt::from(n);
    let mut x: BigInt = (BigInt::one() << p) / BigInt::from(n);
    let mut sum = BigInt::zero();
    let mut j: u64 = 0;
    loop {
        let term = &x / BigInt::from(2 * j + 1);
        if term.is_zero() {
            break;
        }
        sum += term;
        j += 1;
        x /= &n2;
    }
    let hi = &sum + BigInt::from(j) + BigInt::from(2);
    (sum, hi)
}

struct Consts {
    q: BigInt,     // 2^bits
    lo: BigInt,    // lo/q ≤ log₂3
    hi: BigInt,    // log₂3 ≤ hi/q
    w_hi: BigInt,  // w_hi/q ≥ 1/(3·X0·ln2)
    w_lo: BigInt,  // w_lo/q ≤ 1/(3·X0·ln2)
}

fn consts(bits: u64, x0_exp: u64) -> Consts {
    let p = bits + 64;
    let (a3l, a3h) = atanh_fixed(3, p);
    let (a5l, a5h) = atanh_fixed(5, p);
    let ln2_lo = &a3l * 2; // ln2 ∈ [ln2_lo, ln2_hi] / 2^p
    let ln2_hi = &a3h * 2;
    let ln3_lo = (&a3l + &a5l) * 2;
    let ln3_hi = (&a3h + &a5h) * 2;
    let lo = (&ln3_lo << bits) / &ln2_hi;
    let hi = ((&ln3_hi << bits) + &ln2_lo - 1) / &ln2_lo;
    // 1/(3·X0·ln2) = 2^p / (3·2^x0·L)，L = 2^p·ln2
    let num: BigInt = BigInt::one() << (bits + p);
    let den_lo = (&ln2_lo * 3) << x0_exp;
    let den_hi = (&ln2_hi * 3) << x0_exp;
    let w_hi = (&num + &den_lo - 1) / &den_lo;
    let w_lo = &num / &den_hi;
    Consts { q: BigInt::one() << bits, lo, hi, w_hi, w_lo }
}

/// sum_{i=0}^{n-1} floor((a*i+b)/m)（a, b ≥ 0，m > 0）。
fn floor_sum(mut n: BigInt, mut m: BigInt, mut a: BigInt, mut b: BigInt) -> BigInt {
    let mut ans = BigInt::zero();
    loop {
        if a >= m {
            ans += (&n - 1) * &n / 2 * (&a / &m);
            a %= &m;
        }
        if b >= m {
            ans += (&b / &m) * &n;
            b %= &m;
        }
        let y = &a * &n + &b;
        if y < m {
            return ans;
        }
        n = &y / &m;
        b = &y % &m;
        std::mem::swap(&mut m, &mut a);
    }
}

/// sum_{r=l}^{h} floor(a*r/q)
fn range_sum(l: &BigInt, h: &BigInt, a: &BigInt, q: &BigInt) -> BigInt {
    floor_sum(h - l + 1, q.clone(), a.clone(), a * l)
}

/// [l, h] 中 (S, R) 候选数的严格上界：Σ_r #{S : lo·r/q < S ≤ (hi + w_hi)·r/q}。
/// 带宽 r/(3·X0·ln2) 与 r 成正比，所以整段一次算出，不需要用区间端点放大。
fn upper_count(l: &BigInt, h: &BigInt, k: &Consts) -> BigInt {
    let a = &k.hi + &k.w_hi;
    range_sum(l, h, &a, &k.q) - range_sum(l, h, &k.lo, &k.q)
}

/// 单个 R：返回最小的合格 S；Err 表示精度不足以判定。
fn verify(r: &BigInt, k: &Consts) -> Result<Option<BigInt>, ()> {
    let s = &k.lo * r / &k.q + 1;
    let sq = &s * &k.q;
    if sq <= &k.hi * r {
        return Err(()); // 不能确定 S > R·log₂3
    }
    let gap_hi = &sq - &k.lo * r; // ≥ q·(S − R·log₂3)
    let gap_lo = &sq - &k.hi * r; // ≤ q·(S − R·log₂3)
    if gap_hi <= r * &k.w_lo {
        Ok(Some(s)) // 确定满足
    } else if gap_lo > r * &k.w_hi {
        Ok(None) // 确定不满足
    } else {
        Err(())
    }
}

/// 在 [begin, end] 中按 R 从小到大找出前 limit 个候选。
fn scan(begin: &BigInt, end: &BigInt, k: &Consts, limit: usize)
    -> Result<(Vec<(BigInt, BigInt)>, u64), ()> {
    let mut stack = vec![(begin.clone(), end.clone())];
    let mut nodes = 0u64;
    let mut found = Vec::new();
    while let Some((l, h)) = stack.pop() {
        nodes += 1;
        // 先直接验证区间左端点：它是区间里最小的 R，合格就是当前第一个候选。
        // （R ≥ 3·X0·ln2 ≈ 4.9e21 后带宽 ≥ 1，每个 R 都合格，这样不必做 floor_sum。）
        if let Some(s) = verify(&l, k)? {
            found.push((s, l.clone()));
            if found.len() >= limit {
                break;
            }
            if l < h {
                stack.push((&l + 1, h));
            }
            continue;
        }
        if l == h {
            continue;
        }
        if upper_count(&l, &h, k).is_zero() {
            continue;
        }
        let mid = if h > &l * 2 { (&l * &h).sqrt() } else { (&l + &h) / 2 };
        stack.push((&mid + 1, h));
        stack.push((l, mid));
    }
    Ok((found, nodes))
}

fn show(x: &BigInt) -> String {
    let s = x.to_string();
    if s.len() <= 30 { s } else { format!("{}…（{} 位）", &s[..12], s.len()) }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arg = |i: usize, d: u64| args.get(i).map(|s| s.parse::<u64>().expect("bad arg")).unwrap_or(d);
    let max_n = arg(1, 1) as u32;
    let start_n = arg(2, 0) as u32;
    let limit = arg(3, 1) as usize;
    let x0_exp = arg(4, 71);
    assert!(start_n <= max_n && limit >= 1);

    println!("Collatz cycle sieve: 0 < S - R*log2(3) <= R/(3*X0*ln2),  X0 = 2^{}", x0_exp);

    for n in start_n..=max_n {
        let t0 = Instant::now();
        let e1 = 10u32.checked_pow(n).expect("overflow");
        let e2 = 10u32.checked_pow(n + 1).expect("overflow");
        let begin: BigInt = if n == 0 { BigInt::one() } else { BigInt::from(10).pow(e1) };
        let end: BigInt = BigInt::from(10).pow(e2) - 1;
        // 精度按区间左端取；判定不了时加倍。（upper_count 在任何精度下都是严格上界。）
        let mut bits = begin.bits() + x0_exp + 64;
        println!("\n========================================");
        println!("n = {}   {} <= R < 10^{}", n, show(&begin), e2);
        let (k, found, nodes) = loop {
            let k = consts(bits, x0_exp);
            match scan(&begin, &end, &k, limit) {
                Ok((f, nodes)) => break (k, f, nodes),
                Err(()) => bits *= 2,
            }
        };
        println!("  precision {} bits, nodes {}", bits, nodes);
        if limit > 1 {
            let total = upper_count(&begin, &end, &k);
            println!("  candidate (S,R) pairs in this scale (upper bound): {}", show(&total));
        }
        if found.is_empty() {
            println!("  EMPTY: no (S,R) in this scale");
        }
        for (s, r) in &found {
            println!("  R = {:<32} S = {}", show(r), show(s));
        }
        println!("  elapsed {:?}", t0.elapsed());
    }
}
