import TensorRectGrowth
import TensorSixSeeds
import Mathlib.Tactic.Linarith

/-! The four kernel-checked base configurations from TensorSixSeeds combine
with mattdorman's rectangular growth theorem from PR #13485. Four finite
border conditions suffice for every consecutive six-slice format. The
dimension regimes and the choice of parity seeds were isolated in PR #14831. -/
namespace TensorSixGrowth
open CriticalTensor TensorModularMinor

private theorem between {n d q : ℕ} (hd : 0 < d) (lo : d*q < n)
    (hi : n ≤ d*(q+1)) : n ⌈/⌉ d = q+1 := by
  apply le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hi)
  by_contra! h
  exact (not_le_of_gt lo) ((ceilDiv_le_iff_le_mul hd).mp (show n ⌈/⌉ d ≤ q by omega))

theorem count_early (m : ℕ) (lo : 6≤m) (hi : m<20) :
    6*m*(m+1) ⌈/⌉ (2*m+5) = 3*m-3 := by
  obtain ⟨q,rfl⟩ : ∃ q, m=q+6 := ⟨m-6,by omega⟩
  have := between (d:=2*(q+6)+5) (n:=6*(q+6)*(q+6+1)) (q:=3*q+14)
    (by omega) (by nlinarith) (by nlinarith)
  omega

theorem count_late (m : ℕ) (lo : 20≤m) :
    6*m*(m+1) ⌈/⌉ (2*m+5) = 3*m-4 := by
  obtain ⟨q,rfl⟩ : ∃ q, m=q+20 := ⟨m-20,by omega⟩
  have := between (d:=2*(q+20)+5) (n:=6*(q+20)*(q+20+1)) (q:=3*q+55)
    (by omega) (by nlinarith) (by nlinarith)
  omega

theorem six_consecutive_of_borders
    (b6 : RectBorder 6 6 7 2 15 6) (b7 : RectBorder 6 7 8 2 18 6)
    (b20 : RectBorder 6 20 21 2 56 6) (b21 : RectBorder 6 21 22 2 59 6)
    (m : ℕ) (hm : 6≤m) :
    Spans 6 m (m+1) (6*m*(m+1) ⌈/⌉ (2*m+5)) := by
  have cross := cross_width_two 6 (by decide)
  by_cases before : m<20
  · rw [count_early m hm before]
    by_cases even : m%2=0
    · let t := (m-6)/2
      convert grow_rect 6 6 7 2 15 6 t Seed6.spans b6 cross using 1 <;> dsimp [t] <;> omega
    · let t := (m-7)/2
      convert grow_rect 6 7 8 2 18 6 t Seed7.spans b7 cross using 1 <;> dsimp [t] <;> omega
  · rw [count_late m (by omega)]
    by_cases even : m%2=0
    · let t := (m-20)/2
      convert grow_rect 6 20 21 2 56 6 t Fast20.spans b20 cross using 1 <;> dsimp [t] <;> omega
    · let t := (m-21)/2
      convert grow_rect 6 21 22 2 59 6 t Fast21.spans b21 cross using 1 <;> dsimp [t] <;> omega

#print axioms six_consecutive_of_borders
end TensorSixGrowth
