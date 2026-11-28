import TensorChartEightProgress

namespace TensorCertifiedChart
open CriticalTensor

private def chartUsing (a b d : ℕ) : Prop :=
  let c := b+2
  let P := Fin c ⊕ Fin d
  ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
    let dx (k : Fin c) (t : P) (i : Fin a) := x t i-x (.inl k) i
    let dy (k : Fin c) (t : P) (j : Fin b) := y t j-y (.inl k) j
    let V (k : Fin c) := Submodule.span ℂ (Set.range (fun (t : P) (ij : Fin a × Fin b) =>
      dx k t ij.1*dy k t ij.2))
    Function.Surjective (fun (uv : (Fin d → Fin a → ℂ) × (Fin d → Fin b → ℂ)) (k : Fin c) =>
      (V k).mkQ (∑ t : Fin d, z t k • fun ij : Fin a × Fin b =>
        uv.1 t ij.1*dy k (.inr t) ij.2 + dx k (.inr t) ij.1*uv.2 t ij.2))

private theorem too_few_anchors (a b : ℕ) (region : b+2 < a*b) :
    ¬ Spans (a+1) (b+1) (b+2) (b+2) := by
  intro sp
  have bound := TensorSixGrowth.necessary (a:=a) (b:=b) sp
  rw [Nat.mul_comm (b+2) (a+b+(b+2))] at bound
  have cap := (mul_le_mul_iff_left₀ (by omega : 0<b+2)).mp bound
  nlinarith

/-- Below the anchor count natural subtraction in the registered chart is
truncated. In H4's region the chart at that boundary is already impossible,
so the equivalence with the original tangent test holds at every point count. -/
theorem chart_iff_spans_all (a b r : ℕ) (region : b+2 < a*b) :
    chartAt a b r ↔ Spans (a+1) (b+1) (b+2) r := by
  by_cases enough : b+2≤r
  · exact (spans_iff_chart a b r enough).symm
  have small : r≤b+2 := by omega
  have collapse : chartAt a b r = chartAt a b (b+2) := by
    change chartUsing a b (r-(b+2)) = chartUsing a b ((b+2)-(b+2))
    rw [Nat.sub_eq_zero_of_le small, Nat.sub_self]
  have impossible := too_few_anchors a b region
  constructor
  · intro h
    rw [collapse] at h
    exact (impossible ((spans_iff_chart a b (b+2) le_rfl).mpr h)).elim
  · intro h
    exact (impossible (TensorSixGrowth.spans_mono small h)).elim

theorem seven_chart_two_minima (b : ℕ) (hb : 6≤b) :
    let r := 7*(b+1)*(b+2) ⌈/⌉ (6+b+(b+2))
    (∀ k, chartAt 6 b k ↔ r≤k) ∨ (∀ k, chartAt 6 b k ↔ r+1≤k) := by
  have region : b+2 < 6*b := by omega
  have two := TensorSevenGrowth.two_possible_minima (b+1) (by omega)
  dsimp only at two ⊢
  rw [show 2*(b+1)+6=6+b+(b+2) by omega] at two
  rcases two with h|h
  · left; intro k; exact (chart_iff_spans_all 6 b k region).trans (h k)
  · right; intro k; exact (chart_iff_spans_all 6 b k region).trans (h k)

theorem seven_chart_exact (b k : ℕ) (hb : 6≤b) (range : (b+1)%2=0 ∨ b+1<39) :
    chartAt 6 b k ↔ 7*(b+1)*(b+2) ⌈/⌉ (6+b+(b+2)) ≤ k := by
  have th := TensorSevenGrowth.even_and_small_threshold (b+1) k (by omega) range
  rw [show 2*(b+1)+6=6+b+(b+2) by omega] at th
  exact (chart_iff_spans_all 6 b k (by omega)).trans th

#print axioms chart_iff_spans_all
#print axioms seven_chart_two_minima
#print axioms seven_chart_exact
end TensorCertifiedChart
