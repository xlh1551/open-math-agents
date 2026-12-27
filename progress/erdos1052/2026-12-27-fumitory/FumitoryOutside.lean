import FumitoryData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {X G E : Finset ℕ} {v : ChvVector}

theorem fmt_weight_pos (A : Finset ℕ) : 0 < ∏ q ∈ A, flbW q :=
  prod_pos (fun q _ => (flb_unit q).1)

theorem fmt_out_pos (v : ChvVector) (G : Finset ℕ) : 0 < fmtOutside v G := by
  have r := fmt_ratio_pos v
  have den := fmt_weight_pos G
  have num := fmt_weight_pos flbD
  have rate := zero_lt_one.trans_le flb_rate
  have fixed : 0 < eutTail * cinPair true := by norm_num [eutTail, cinPair]
  have cap : 0 < csmU false := by unfold csmU; positivity
  unfold fmtOutside
  positivity

/-- Three selectable paid keys have outside weight one and can be
inserted or deleted without changing the product. -/
theorem fmt_discount (sub : X ⊆ fgpKeys) :
    (∏ q ∈ flbD \ X, flbW q) * (∏ q ∈ X, flbW q) = ∏ q ∈ flbD, flbW q := by
  have eq : (flbD ∪ X) \ X = flbD \ X := by
    ext q
    simp only [mem_sdiff, mem_union]
    tauto
  rw [←eq, prod_sdiff (show X ⊆ flbD ∪ X from subset_union_right)]
  symm
  apply prod_subset subset_union_left
  intro q qm out
  exact (fmt_keys q (sub ((mem_union.mp qm).resolve_left out))).2 out

theorem fmt_outside (sub : X ⊆ fgpKeys) (split : X = G ∪ E) (dis : Disjoint G E)
    (bound : flbRate^21 * (eutTail * cinPair true * (fmtRatio v * ∏ q ∈ flbD \ X, flbW q)) ≤
      flbRate^fmtBits v * csmU false) :
    fmtOutside v G * (∏ q ∈ E, 1/flbW q) ≤ 1 := by
  have cap : 0 < csmU false := by unfold csmU; positivity
  have den := mul_pos (pow_pos (zero_lt_one.trans_le flb_rate) (fmtBits v)) cap
  have step := mul_le_mul_of_nonneg_right bound (fmt_weight_pos X).le
  rw [fmtOutside, prod_div_distrib, prod_const_one, div_mul_div_comm, mul_one,
    div_le_one (mul_pos (mul_pos den (fmt_weight_pos G)) (fmt_weight_pos E)),
    ←fmt_discount sub]
  have join : (∏ q ∈ X, flbW q) = (∏ q ∈ G, flbW q) * (∏ q ∈ E, flbW q) := by
    rw [split, prod_union dis]
  rw [mul_assoc (flbRate^fmtBits v * csmU false), ←join]
  simpa only [mul_assoc] using step

#print axioms fmt_weight_pos
#print axioms fmt_out_pos
#print axioms fmt_discount
#print axioms fmt_outside

end FiveSeedForest
