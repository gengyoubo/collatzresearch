//! G3.1 数值（三）：实位密度 ρ∞(S, R)。
//!
//! 每个长度 S、R 个奇数步的串 w 都给出一个**有理循环**：x₀ = c/D（c 按 `wRem` 的递推，D = 2^S − 3^R），
//! 沿 w 迭代 x ↦ (3x+1)/2（奇数步）或 x/2（偶数步），S 步后回到 x₀（Böhm–Sontacchi 对有理数同样成立）。
//! 若 w 是真正的非平凡整数循环，则这个有理循环的**所有**元素都是 ≥ 3 的整数（Lean：`cycle_ge_three`）。
//! 实位密度 ρ∞ = #{w : 有理循环所有元素 ≥ 3} / C(S, R)，修正后的主项 = C(S, R)·ρ∞ / D。
//!
//! 计算全部用精确大整数：记 cᵢ = D·xᵢ（整数），则
//!   奇数步 c ↦ (3c + D)/2，偶数步 c ↦ c/2，条件 xᵢ ≥ 3 ⇔ cᵢ ≥ 3D。
//! cᵢ 的奇偶就是第 i 位（D 是奇数），程序会检查这一点以及 S 步后回到 c₀。
//!
//! C(S, R) ≤ EXACT 时穷举，否则均匀抽样 N 个串。
//! 范围：5 ≤ S ≤ SMAX，R 在锥 3^R < 2^S、2^S·3^R ≤ 10^R 里。
//! 用法：arch_density [SMAX=300] [N=20000] [EXACT=3000000] [输出=arch_density.csv]

use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

type Big = Vec<u64>;

fn zero(l: usize) -> Big {
    vec![0; l]
}
fn mul_small_add(a: &mut Big, m: u64, add: &Big) {
    // a = a·m + add
    let mut carry: u128 = 0;
    for i in 0..a.len() {
        let t = (a[i] as u128) * (m as u128) + (add[i] as u128) + carry;
        a[i] = t as u64;
        carry = t >> 64;
    }
    assert!(carry == 0, "溢出");
}
fn mul_small(a: &mut Big, m: u64) {
    let mut carry: u128 = 0;
    for x in a.iter_mut() {
        let t = (*x as u128) * (m as u128) + carry;
        *x = t as u64;
        carry = t >> 64;
    }
    assert!(carry == 0, "溢出");
}
fn add_pow2(a: &mut Big, k: usize) {
    let mut i = k / 64;
    let mut carry = 1u64 << (k % 64);
    while carry != 0 {
        let (s, o) = a[i].overflowing_add(carry);
        a[i] = s;
        carry = o as u64;
        i += 1;
    }
}
fn shr1(a: &mut Big) {
    let l = a.len();
    for i in 0..l {
        let hi = if i + 1 < l { a[i + 1] << 63 } else { 0 };
        a[i] = (a[i] >> 1) | hi;
    }
}
fn sub(a: &Big, b: &Big) -> Big {
    let mut r = a.clone();
    let mut borrow = 0u64;
    for i in 0..r.len() {
        let (s1, o1) = r[i].overflowing_sub(b[i]);
        let (s2, o2) = s1.overflowing_sub(borrow);
        r[i] = s2;
        borrow = (o1 || o2) as u64;
    }
    assert!(borrow == 0);
    r
}
fn ge(a: &Big, b: &Big) -> bool {
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    true
}

struct Ctx {
    s: usize,
    d: Big,
    d3: Big,
    zero: Big,
}

/// 有理循环所有元素 ≥ 3？
fn all_ge3(ctx: &Ctx, w: &[u8], check: bool) -> bool {
    let mut c = ctx.zero.clone();
    for k in 0..ctx.s {
        if w[k] == 1 {
            mul_small(&mut c, 3);
            add_pow2(&mut c, k);
        }
    }
    let c0 = if check { Some(c.clone()) } else { None };
    for i in 0..ctx.s {
        if !ge(&c, &ctx.d3) {
            return false;
        }
        if check {
            assert_eq!((c[0] & 1) as u8, w[i], "奇偶与串不符");
        }
        if w[i] == 1 {
            mul_small_add(&mut c, 3, &ctx.d);
        }
        shr1(&mut c);
    }
    if let Some(c0) = c0 {
        assert!(c == c0, "S 步后没有回到 c₀");
    }
    true
}

fn binom_f(n: usize, k: usize) -> f64 {
    let mut c = 1f64;
    for i in 0..k {
        c = c * (n - i) as f64 / (i + 1) as f64;
    }
    c
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        ((self.next() as u128 * n as u128) >> 64) as u64
    }
}

fn run(s: usize, r: usize, n: u64, exact: f64) -> (char, u64, u64) {
    let l = (s + 40) / 64 + 2;
    let mut p3 = zero(l);
    p3[0] = 1;
    for _ in 0..r {
        mul_small(&mut p3, 3);
    }
    let mut p2 = zero(l);
    add_pow2(&mut p2, s);
    let d = sub(&p2, &p3);
    let mut d3 = d.clone();
    mul_small(&mut d3, 3);
    let ctx = Ctx { s, d, d3, zero: zero(l) };
    let mut w = vec![0u8; s];
    if binom_f(s, r) <= exact && s <= 63 {
        // 穷举（Gosper）
        let mut m: u64 = (1u64 << r) - 1;
        let lim: u64 = 1u64 << s;
        let (mut tot, mut ok) = (0u64, 0u64);
        while m < lim {
            for k in 0..s {
                w[k] = ((m >> k) & 1) as u8;
            }
            if all_ge3(&ctx, &w, tot < 50) {
                ok += 1;
            }
            tot += 1;
            let c = m & m.wrapping_neg();
            let rr = m + c;
            m = (((rr ^ m) >> 2) / c) | rr;
        }
        ('E', tot, ok)
    } else {
        let mut rng = Rng(((s as u64) << 32) ^ (r as u64) ^ 0x5DEECE66D);
        let mut ok = 0u64;
        for t in 0..n {
            // 选择抽样：均匀的 R 元子集
            let mut need = r as u64;
            for k in 0..s {
                let left = (s - k) as u64;
                if rng.below(left) < need {
                    w[k] = 1;
                    need -= 1;
                } else {
                    w[k] = 0;
                }
            }
            if all_ge3(&ctx, &w, t < 50) {
                ok += 1;
            }
        }
        ('S', n, ok)
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let smax: usize = a.get(1).map(|x| x.parse().unwrap()).unwrap_or(300);
    let n: u64 = a.get(2).map(|x| x.parse().unwrap()).unwrap_or(20000);
    let exact: f64 = a.get(3).map(|x| x.parse().unwrap()).unwrap_or(3e6);
    let out = a.get(4).cloned().unwrap_or_else(|| "arch_density.csv".into());
    let l23 = 3f64.log2();
    let l103 = (10f64 / 3.0).log2();
    let mut tasks = Vec::new();
    for s in 5..=smax {
        let rmin = ((s as f64) / l103 - 1e-9).ceil() as usize;
        let rmax = ((s as f64) / l23) as usize + 1;
        for r in rmin.max(1)..=rmax {
            // 精确判断锥：3^R < 2^S 且 2^S·3^R ≤ 10^R，用 log 加一点余量后再精确确认
            let lhs3 = r as f64 * l23;
            if lhs3 >= s as f64 + 1e-9 {
                continue;
            }
            if s as f64 > r as f64 * l103 + 1e-9 {
                continue;
            }
            tasks.push((s, r));
        }
    }
    tasks.sort_by_key(|&(s, r)| std::cmp::Reverse(s * s * r));
    eprintln!("任务数 {}", tasks.len());
    let next = AtomicUsize::new(0);
    let res: Mutex<Vec<(usize, usize, char, u64, u64)>> = Mutex::new(Vec::new());
    let nt = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(4);
    std::thread::scope(|sc| {
        for _ in 0..nt {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= tasks.len() {
                    break;
                }
                let (s, r) = tasks[i];
                let (m, tot, ok) = run(s, r, n, exact);
                res.lock().unwrap().push((s, r, m, tot, ok));
            });
        }
    });
    let mut v = res.into_inner().unwrap();
    v.sort();
    let mut f = BufWriter::new(File::create(&out).unwrap());
    writeln!(f, "S,R,method,n,ok").unwrap();
    for (s, r, m, tot, ok) in &v {
        writeln!(f, "{},{},{},{},{}", s, r, m, tot, ok).unwrap();
    }
    eprintln!("写入 {}（{} 行）", out, v.len());
}
