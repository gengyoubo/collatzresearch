import Std

/-! 第二十九篇，原 2024 步字的 53、59、65、71、77 五个切口。 -/
namespace Collatz.WindowChain

def step1 (x : Nat) := 27 * ((x + 33) / 64) + 13
def step2 (x : Nat) := 243 * ((x + 35) / 64) + 107
def step3 (x : Nat) := 81 * ((x + 48) / 64) + 20
def step4 (x : Nat) := 729 * (x / 64) + 728
def lastCut (x : Nat) := step4 (step3 (step2 (step1 x)))

/-- 仅用三进历史与共同归一化高度单调性。 -/
theorem greedy {a b c d e : Nat}
    (h1 : 27*a ≤ 64*b) (r1 : b % 27 = 13)
    (h2 : 243*b ≤ 64*c) (r2 : c % 243 = 107)
    (h3 : 81*c ≤ 64*d) (r3 : d % 81 = 20)
    (h4 : 729*d ≤ 64*e) (r4 : e % 729 = 728) :
    lastCut a ≤ e := by
  have u : step1 a ≤ b := by unfold step1; omega
  have v : step2 (step1 a) ≤ c := by unfold step2; omega
  have w : step3 (step2 (step1 a)) ≤ d := by unfold step3; omega
  unfold lastCut step4
  omega

def startAt (i : Nat) := 2075222429 + 729*i
def check (i : Nat) : Bool :=
  decide (387420489 * startAt i + 7253911574 ≤ 16777216 * lastCut (startAt i))

theorem finite_check : (List.range 5701).all check = true := by
  native_decide

theorem min_cost {a b c d e : Nat}
    (lo : 2075222429 ≤ a) (hi : a ≤ 2079378137) (r0 : a % 729 = 728)
    (h1 : 27*a ≤ 64*b) (r1 : b % 27 = 13)
    (h2 : 243*b ≤ 64*c) (r2 : c % 243 = 107)
    (h3 : 81*c ≤ 64*d) (r3 : d % 81 = 20)
    (h4 : 729*d ≤ 64*e) (r4 : e % 729 = 728) :
    387420489 * a + 7253911574 ≤ 16777216 * e := by
  let i := (a - 2075222429) / 729
  have bound : i < 5701 := by unfold i; omega
  have eq : startAt i = a := by unfold startAt i; omega
  have cert := List.all_eq_true.mp finite_check i (List.mem_range.mpr bound)
  unfold check at cert
  have t := of_decide_eq_true cert
  rw [eq] at t
  have u := greedy h1 r1 h2 r2 h3 r3 h4 r4
  omega

/-- 各段在同长同重下把 1 后移，得到分段校正上界。 -/
theorem envelope {a b c d e : Nat}
    (h1 : 64*b ≤ 27*a+152)
    (h2 : 64*c ≤ 243*b+422)
    (h3 : 64*d ≤ 81*c+260)
    (h4 : 64*e ≤ 729*d+665) :
    16777216 * e ≤ 387420489 * a + 4726510856 := by
  omega

theorem attained : 16777216 * lastCut 2078352026 =
    387420489 * 2078352026 + 7253911574 := by decide

theorem no_chain {a b c d e : Nat}
    (lo : 2075222429 ≤ a) (hi : a ≤ 2079378137) (r0 : a % 729 = 728)
    (h1 : 27*a ≤ 64*b) (r1 : b % 27 = 13)
    (h2 : 243*b ≤ 64*c) (r2 : c % 243 = 107)
    (h3 : 81*c ≤ 64*d) (r3 : d % 81 = 20)
    (h4 : 729*d ≤ 64*e) (r4 : e % 729 = 728)
    (cap : 16777216 * e ≤ 387420489 * a + 4726510856) : False := by
  have := min_cost lo hi r0 h1 r1 h2 r2 h3 r3 h4 r4
  omega

end Collatz.WindowChain
