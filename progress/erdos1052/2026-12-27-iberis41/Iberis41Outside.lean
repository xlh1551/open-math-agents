import Iberis41Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {X G E : Finset ℕ} {v : ChvVector}

theorem ibs_weight_pos (A : Finset ℕ) : 0 < ∏ q ∈ A, hbwW q :=
  prod_pos (fun q _ => (hbw_unit q).1)

theorem ibs_out_pos (v : ChvVector) (G : Finset ℕ) : 0 < ibsOutside v G := by
  have r := ibs_ratio_pos v
  have den := ibs_weight_pos G
  have num := ibs_weight_pos hbwD
  have rate := zero_lt_one.trans_le hbw_rate
  have fixed : 0 < hthTail 10 20 := by norm_num [hthTail]
  have cap : 0 < csmU false := by unfold csmU; positivity
  unfold ibsOutside
  positivity

/-- Eleven selectable keys have outside weight one and can be
inserted or deleted without changing the product. -/
theorem ibs_discount (sub : X ⊆ hyrKeys) :
    (∏ q ∈ hbwD \ X, hbwW q) * (∏ q ∈ X, hbwW q) = ∏ q ∈ hbwD, hbwW q := by
  have eq : (hbwD ∪ X) \ X = hbwD \ X := by
    ext q
    simp only [mem_sdiff, mem_union]
    tauto
  rw [←eq, prod_sdiff (show X ⊆ hbwD ∪ X from subset_union_right)]
  symm
  apply prod_subset subset_union_left
  intro q qm out
  exact (ibs_keys q (sub ((mem_union.mp qm).resolve_left out))).2 out

theorem ibs_outside (sub : X ⊆ hyrKeys) (split : X = G ∪ E) (dis : Disjoint G E)
    (bound : hbwRate^15 * (hthTail 10 20 * (ibsRatio v * ∏ q ∈ hbwD \ X, hbwW q)) ≤
      hbwRate^ibsBits v * csmU false) :
    ibsOutside v G * (∏ q ∈ E, 1/hbwW q) ≤ 1 := by
  have cap : 0 < csmU false := by unfold csmU; positivity
  have den := mul_pos (pow_pos (zero_lt_one.trans_le hbw_rate) (ibsBits v)) cap
  have step := mul_le_mul_of_nonneg_right bound (ibs_weight_pos X).le
  rw [ibsOutside, prod_div_distrib, prod_const_one, div_mul_div_comm, mul_one,
    div_le_one (mul_pos (mul_pos den (ibs_weight_pos G)) (ibs_weight_pos E)),
    ←ibs_discount sub]
  have join : (∏ q ∈ X, hbwW q) = (∏ q ∈ G, hbwW q) * (∏ q ∈ E, hbwW q) := by
    rw [split, prod_union dis]
  rw [mul_assoc (hbwRate^ibsBits v * csmU false), ←join]
  simpa only [mul_assoc] using step

#print axioms ibs_weight_pos
#print axioms ibs_out_pos
#print axioms ibs_discount
#print axioms ibs_outside

end FiveSeedForest
