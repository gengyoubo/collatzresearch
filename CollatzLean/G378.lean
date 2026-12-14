import CollatzLean.G3Marked
import CollatzLean.G7Overlap
import CollatzLean.G8Jets

/-! # G3、G7、G8 的统一入口
三个原始命题的定义分别在 OpenGoals、G7、G8 中。
这里复用原命题和等价定理，不把待证命题作为公理。 -/

namespace Collatz.G378
open G3Marked

/-- 三个目标同时成立。 -/
def Goals : Prop := G3 ∧ G7 ∧ G8

theorem goals_iff_G3 : Goals ↔ G3 :=
  ⟨fun h => h.1, fun h => ⟨h, G7_of_G3 h, G8_of_G3 h⟩⟩

theorem goals_iff_G7 : Goals ↔ G7 := goals_iff_G3.trans G7_iff_G3.symm
theorem goals_iff_G8 : Goals ↔ G8 := goals_iff_G3.trans G8_iff_G3.symm

/-- 从固定窗口根基估计与长循环的正比例下界，同时推出三个原命题。 -/
theorem of_radical_and_floor (localBound : MarkedRadical) (floorBound : ExcessFloor) :
    G3 ∧ G7 ∧ G8 :=
  goals_iff_G3.mpr (G3_of_windows (radical_to_window localBound) floorBound)

/-- 若窗口根基估计成立，剩余的长循环下界与三个原命题的合取等价。 -/
theorem goals_iff_floor (localBound : MarkedRadical) :
    Goals ↔ ExcessFloor :=
  goals_iff_G3.trans (G3_iff_floor (radical_to_window localBound))

end Collatz.G378
