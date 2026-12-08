//! 枚举 G4 定义域里的合法 (R, S)：R, S ≥ 1，3^R < 2^S ≤ (16/5)^R。
//!
//! 精确判定（无浮点）：记 bitlen(x) 为 x 的二进制位数，则对正整数 x，x < 2^k ⇔ bitlen(x) ≤ k。
//!   * 3^R < 2^S          ⇔ S ≥ bitlen(3^R)                =: S_min(R)
//!   * 2^S ≤ (16/5)^R     ⇔ 5^R·2^S ≤ 2^{4R} ⇔ 5^R ≤ 2^{4R−S}
//!                        ⇔ 5^R < 2^{4R−S}（5^R 是奇数且 > 1，不是 2 的幂）
//!                        ⇔ S ≤ 4R − bitlen(5^R)          =: S_max(R)
//! 所以第 R 行的合法 S 恰好是 S_min(R) ..= S_max(R)。
//! 3^R、5^R 用自写的大整数逐步乘 3、乘 5 得到。
//!
//! 用法：g4_pairs [目标组数，默认 1000000] [输出文件，默认 g4_pairs.csv]

use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};

/// 小端 u32 limb 的无符号大整数，只需要“乘一个小数”和“位数”。
struct Big(Vec<u32>);

impl Big {
    fn one() -> Self {
        Big(vec![1])
    }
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

/// 小范围（R ≤ 31，16^R 放得进 u128）用直接整数比较交叉检验 bitlen 判定。
fn self_check() {
    let mut p3 = Big::one();
    let mut p5 = Big::one();
    for r in 1u32..=31 {
        p3.mul_small(3);
        p5.mul_small(5);
        let s_min = p3.bitlen() as i64;
        let s_max = 4 * r as i64 - p5.bitlen() as i64;
        let three = 3u128.pow(r);
        let five = 5u128.pow(r);
        let sixteen = 16u128.pow(r);
        for s in 1u32..=2 * r {
            let two = 1u128 << s;
            let direct = three < two && two * five <= sixteen;
            let by_bits = (s as i64) >= s_min && (s as i64) <= s_max;
            assert_eq!(direct, by_bits, "self-check failed at R={r}, S={s}");
        }
    }
}

fn main() -> std::io::Result<()> {
    let args: Vec<String> = env::args().collect();
    let target: u64 = args.get(1).map(|s| s.parse().expect("目标组数")).unwrap_or(1_000_000);
    let out_path = args.get(2).cloned().unwrap_or_else(|| "g4_pairs.csv".to_string());

    self_check();
    println!("自检通过：R ≤ 31 时 bitlen 判定与直接整数比较一致");

    let mut w = BufWriter::new(File::create(&out_path)?);
    writeln!(w, "R,S")?;

    let mut p3 = Big::one();
    let mut p5 = Big::one();
    let mut count: u64 = 0;
    let mut r: u64 = 0;
    let mut empty_rows: Vec<u64> = Vec::new();
    let mut first_rows: Vec<(u64, i64, i64)> = Vec::new();
    let mut max_per_row = 0i64;

    while count < target {
        r += 1;
        p3.mul_small(3);
        p5.mul_small(5);
        let s_min = p3.bitlen() as i64;
        let s_max = 4 * r as i64 - p5.bitlen() as i64;
        let n = (s_max - s_min + 1).max(0);
        if n == 0 {
            empty_rows.push(r);
        } else if first_rows.len() < 15 {
            first_rows.push((r, s_min, s_max));
        }
        max_per_row = max_per_row.max(n);
        let mut s = s_min;
        while s <= s_max && count < target {
            writeln!(w, "{r},{s}")?;
            count += 1;
            s += 1;
        }
    }
    w.flush()?;

    let a = 3f64.log2();
    let b = 3.2f64.log2();
    println!("写出 {count} 组合法 (R,S) 到 {out_path}");
    println!("用到的 R 范围：1..={r}（最后一行可能只取了一部分 S）");
    println!("单行最多 {max_per_row} 个 S；理论宽度 R·(log2 3.2 − log2 3) = R·{:.6}", b - a);
    println!(
        "R ≤ N 的总组数 ≈ N²·{:.6}/2 = {:.0}（N = {r}）",
        b - a,
        (r as f64).powi(2) * (b - a) / 2.0
    );
    println!("没有合法 S 的 R（共 {} 个）：{:?}", empty_rows.len(), empty_rows);
    println!("前几个非空行 (R, S_min, S_max)：");
    for (r, lo, hi) in first_rows {
        println!("  R={r:>3}: S = {lo}..={hi}");
    }
    Ok(())
}
