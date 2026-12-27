import CynaraDeficit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S W L : Finset ℕ} {b : Bool}

/-- The three recorded free terminals keep their original prices.
Elsewhere any excess above one can be retained as a separate factor,
including at vertices that are not terminals. -/
noncomputable def cynPrice (q : ℕ) : ℚ :=
  if q ∈ ({7,31,127} : Finset ℕ) then ctiFactor true q else min 1 (ctiFactor true q)

noncomputable def cynBonus (q : ℕ) : ℚ :=
  if q ∈ ({7,31,127} : Finset ℕ) then 1 else max 1 (ctiFactor true q)

def cynGain (m : ℕ) : ℚ := if m ≤ 62 then 251329/251314 else 1

theorem cyn_price_pos (h : 1 < q) : 0 < cynPrice q := by
  unfold cynPrice
  split
  · exact cti_factor_pos true h
  exact lt_min zero_lt_one (cti_factor_pos true h)

theorem cyn_bonus (q : ℕ) : 1 ≤ cynBonus q := by
  unfold cynBonus
  split
  · exact le_rfl
  exact le_max_left _ _

theorem cyn_split (q : ℕ) : cynBonus q * cynPrice q = ctiFactor true q := by
  unfold cynBonus cynPrice
  split
  · exact one_mul _
  rcases le_total 1 (ctiFactor true q) with h|h
  · rw [max_eq_right h, min_eq_left h, mul_one]
  rw [max_eq_left h, min_eq_right h, one_mul]

theorem cyn_big (res : q%6 = 1) (high : 58000 ≤ q) :
    (251329/251314 : ℚ) ≤ cynBonus q := by
  have rate : ctiL true ≤ ctiL true ^ branchCost q := by
    simpa only [pow_one] using pow_le_pow_right₀ (cti_rate true) (cyn_cost res)
  have low : (58000:ℚ) ≤ q := by exact_mod_cast high
  have miss : q ∉ ({7,31,127} : Finset ℕ) := by simp; omega
  rw [cynBonus, if_neg miss]
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right rate (cti_y_pos true (show 1 < q by omega)).le)
  rw [cti_lambda, ctiY, ctiC, cti_zero (by omega : 13000 ≤ q), ←mul_div_assoc,
    le_div_iff₀ (by positivity : (0:ℚ) < q+1)]
  norm_num
  linarith only [low]

theorem cyn_gain (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cynGain m ≤ ∏ p ∈ csmW n S b L, cynBonus p := by
  intro m
  unfold cynGain
  split_ifs with cap
  · obtain ⟨q, qm, big⟩ := cyn_extra D large ha hb roots cap
    have res := (crl_plain D (csm_mem qm).1 (csm_mem qm).2.1).2.2
    rw [←mul_prod_erase _ cynBonus qm]
    exact (cyn_big res big).trans (le_mul_of_one_le_right
      (zero_le_one.trans (cyn_bonus q)) (one_le_prod fun p _ => cyn_bonus p))
  exact one_le_prod fun p _ => cyn_bonus p

/-- A price reduced to one still covers the paired inequality because
every multiplier from a child is at least one. -/
theorem cyn_weight (D : Data n S) (C : chrClosed n S W) :
    (∏ p ∈ W, cynBonus p) * (∏ r ∈ arn_terminals W, cynPrice r) ≤
      ctiL true ^ (∑ r ∈ W, branchCost r) * arnRatio W := by
  have pr (r : ℕ) (h : r ∈ W) : 1 < r := (ced_spec D (C.1 h)).1.one_lt
  let L := arn_terminals W
  let U := W \ L
  have leaves : L ⊆ W := filter_subset _ _
  have inside : U ⊆ W := sdiff_subset
  obtain ⟨f, inj, spec⟩ := chr_injection D C.1
  have cover : U.image f ⊆ W := by
    intro q qm
    obtain ⟨r, rm, rfl⟩ := mem_image.mp qm
    exact (spec r rm).1
  have boost : (∏ r ∈ U, ctiBoost true (f r)) ≤ ∏ q ∈ W, ctiBoost true q := by
    rw [←prod_image inj]
    exact prod_le_prod_of_subset_of_one_le cover
      (fun _ h => zero_le_one.trans (cti_boost true (pr _ (cover h))))
      (fun _ h _ => cti_boost true (pr _ h))
  have pair : 1 ≤ (∏ r ∈ U, cynPrice r)*(∏ q ∈ W, ctiBoost true q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left boost
      (prod_nonneg (fun _ h => (cyn_price_pos (pr _ (inside h))).le)))
    rw [←prod_mul_distrib]
    apply one_le_prod
    intro r rm
    obtain ⟨qm, dv, least⟩ := spec r rm
    have step := cti_step true D C (inside rm) qm dv least
    unfold cynPrice
    split
    · exact step
    rcases le_total 1 (ctiFactor true r) with h|h
    · rw [min_eq_left h, one_mul]
      exact cti_boost true (pr _ qm)
    rw [min_eq_right h]
    exact step
  have split : (∏ r ∈ U, cynPrice r)*(∏ r ∈ L, cynPrice r) =
      ∏ r ∈ W, cynPrice r := prod_sdiff leaves
  have price : (∏ r ∈ L, cynPrice r) ≤
      (∏ r ∈ W, cynPrice r)*(∏ q ∈ W, ctiBoost true q) := by
    rw [←split, mul_right_comm]
    exact le_mul_of_one_le_left (prod_nonneg fun _ h => (cyn_price_pos (pr _ (leaves h))).le) pair
  apply le_trans (mul_le_mul_of_nonneg_left price
    (prod_nonneg fun p _ => zero_le_one.trans (cyn_bonus p)))
  rw [←mul_assoc, ←prod_mul_distrib, ←prod_mul_distrib]
  calc
    _ = ∏ r ∈ W, ctiL true ^ branchCost r * ((r:ℚ)/(r+1)) := by
      apply prod_congr rfl
      intro r rm
      rw [cyn_split]
      exact cti_cancel true (pr _ rm)
    _ ≤ ctiL true ^ (∑ r ∈ W, branchCost r) * arnRatio W := by
      apply le_of_eq
      unfold arnRatio
      rw [prod_mul_distrib, prod_pow_eq_pow_sum]

#print axioms cyn_price_pos
#print axioms cyn_bonus
#print axioms cyn_split
#print axioms cyn_big
#print axioms cyn_gain
#print axioms cyn_weight

end FiveSeedForest
