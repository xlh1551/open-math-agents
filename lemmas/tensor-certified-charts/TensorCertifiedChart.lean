import TensorAnchorChartGeometry
import SevenTwoPossibleMinima

namespace TensorCertifiedChart
open CriticalTensor

/-- The registered H4 difference-chart predicate at an arbitrary point count. -/
def chartAt (a b r : ℕ) : Prop :=
  let c := b+2
  let d := r-c
  let P := Fin c ⊕ Fin d
  ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
    let dx (k : Fin c) (t : P) (i : Fin a) := x t i-x (.inl k) i
    let dy (k : Fin c) (t : P) (j : Fin b) := y t j-y (.inl k) j
    let V (k : Fin c) := Submodule.span ℂ (Set.range (fun (t : P) (ij : Fin a × Fin b) =>
      dx k t ij.1*dy k t ij.2))
    Function.Surjective (fun (uv : (Fin d → Fin a → ℂ) × (Fin d → Fin b → ℂ)) (k : Fin c) =>
      (V k).mkQ (∑ t : Fin d, z t k • fun ij : Fin a × Fin b =>
        uv.1 t ij.1*dy k (.inr t) ij.2 + dx k (.inr t) ij.1*uv.2 t ij.2))

theorem spans_iff_chart (a b r : ℕ) (hc : b+2≤r) :
    Spans (a+1) (b+1) (b+2) r ↔ chartAt a b r := by
  have h := ConsecutiveChart.witness_iff_difference a b (b+2) (r-(b+2))
  change Spans (a+1) (b+1) (b+2) (b+2+(r-(b+2))) ↔ chartAt a b r at h
  rwa [show b+2+(r-(b+2))=r by omega] at h

/- The capacity bound from mattdorman's parent reduction. -/
theorem anchor_capacity (a b : ℕ) (ha : 5 ≤ a) (hab : a ≤ b) (region : b+2<a*b) :
    let c := b+2
    let r := (a+1)*(b+1)*c ⌈/⌉ (a+b+c)
    c≤r ∧ r≤a*b+1 := by
  intro c r
  have positive : 0<a+b+c := by dsimp [c]; omega
  have cap : (a+1)*(b+1)*c ≤ (a+b+c)*r := (ceilDiv_le_iff_le_mul positive).mp le_rfl
  have dim : a+b+c ≤ (a+1)*(b+1) := by dsimp [c]; nlinarith
  constructor
  · exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right c dim).trans cap) positive
  · apply (ceilDiv_le_iff_le_mul positive).mpr
    have small : c≤a*b+1 := by dsimp [c]; omega
    nlinarith only [Nat.mul_le_mul_left (a+b) small]

/-- The parent's exact H4 conclusion for all even middle dimensions in the
seven-slice family and all middle dimensions from seven through 38. -/
theorem seven_at_expected (b : ℕ) (hb : 6≤b) (range : (b+1)%2=0 ∨ b+1<39) :
    chartAt 6 b (7*(b+1)*(b+2) ⌈/⌉ (6+b+(b+2))) := by
  let r := 7*(b+1)*(b+2) ⌈/⌉ (6+b+(b+2))
  have enough : b+2≤r := (anchor_capacity 6 b (by decide) hb (by omega)).1
  apply (spans_iff_chart 6 b r enough).mp
  have hit := TensorSevenGrowth.even_and_small (b+1) (by omega) range
  simpa only [show 2*(b+1)+6=6+b+(b+2) by omega] using hit

/-- Every larger odd middle dimension has an anchored chart at one extra point. -/
theorem seven_one_extra (b : ℕ) (hb : 6≤b) :
    chartAt 6 b ((7*(b+1)*(b+2) ⌈/⌉ (6+b+(b+2)))+1) := by
  let r := 7*(b+1)*(b+2) ⌈/⌉ (6+b+(b+2))
  have enough : b+2≤r := (anchor_capacity 6 b (by decide) hb (by omega)).1
  apply (spans_iff_chart 6 b (r+1) (by omega)).mp
  have hit := TensorSevenGrowth.all_sizes_plus_one (b+1) (by omega)
  simpa only [show 2*(b+1)+6=6+b+(b+2) by omega] using hit

#print axioms spans_iff_chart
#print axioms seven_at_expected
#print axioms seven_one_extra
end TensorCertifiedChart
