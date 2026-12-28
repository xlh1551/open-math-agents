import Laurel53Weights

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n p q r : ℕ} {S W : Finset ℕ}

theorem lrw_den (q : ℕ) : 0 < (lrwDen q : ℚ) := by
  have pos := (lrw_bound q).1
  unfold lrwDen
  positivity

theorem lrw_low_eq (q : ℕ) :
    lrwLow q = lrwRate^lrwExp q * ((q:ℚ)/(q+1)) / lrwW q := by
  have pos : 0 < (lrwScale q : ℚ) := by exact_mod_cast (lrw_bound q).1
  unfold lrwLow lrwNum lrwDen lrwRate lrwW
  push_cast
  rw [div_pow]
  field_simp

theorem lrw_low (hit : q ∈ lrsKeys) : lrwLow q ≤ lrwBoost q := by
  have le : lrwExp q ≤ branchCost q :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp (lrw_rows hit).1
  rw [lrw_low_eq, lrwBoost]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ lrw_rate le) (by positivity)) (lrw_unit q).1.le

theorem lrw_boost (D : Data n S) (C : chrClosed n S W)
    (cover : ∀ q ∈ W, q < 14000 → q ∈ lrsKeys) (qm : q ∈ W) : 1 ≤ lrwBoost q := by
  by_cases small : q < 14000
  · have hit := cover q qm small
    apply le_trans _ (lrw_low hit)
    rw [lrwLow, one_le_div (lrw_den q)]
    exact_mod_cast (lrw_rows hit).2.1
  have big := le_of_not_gt small
  have rem := (ced_spec D (C.1 qm)).2
  have ge : 1 ≤ branchCost q :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp (by rw [pow_one]; omega)
  have rate := pow_le_pow_right₀ lrw_rate ge
  rw [pow_one] at rate
  rw [lrwBoost, lrw_large big, div_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right rate (by positivity : 0 ≤ (q:ℚ)/(q+1)))
  rw [←mul_div_assoc, one_le_div (by positivity : (0:ℚ) < q+1), lrwRate]
  have lo : (14000:ℚ) ≤ q := by exact_mod_cast big
  linarith only [lo]

theorem lrw_left (q : ℕ) : 0 < lrwLeft q ∧ lrwLeft q ≤ 1 := by
  unfold lrwLeft
  split
  · exact lrw_unit q
  exact ⟨zero_lt_one, le_rfl⟩

theorem lrw_single (hit : p ∈ lrsKeys)
    (pay : 1000000000 * lrwDen p ≤ lrwScale r * lrwNum p) :
    1 ≤ lrwW r * lrwBoost p := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (lrw_low hit) (lrw_unit r).1.le)
  rw [lrwW, lrwLow, div_mul_div_comm, one_le_div (mul_pos (by norm_num) (lrw_den p))]
  exact_mod_cast pay

/-- A single recorded child suffices except at 6277, which spends two boosts.
For the unit and discounted rows the empty product suffices. -/
theorem lrw_step (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (cover : ∀ q ∈ W, q < 14000 → q ∈ lrsKeys) (rm : r ∈ W) :
    lrwLeft r ≤ lrwW r * ∏ q ∈ ordinaryChildren W r, lrwBoost q := by
  have ge (q : ℕ) (h : q ∈ ordinaryChildren W r) :=
    lrw_boost D C cover (mem_filter.mp h).1
  have easy (le : lrwLeft r ≤ lrwW r) :
      lrwLeft r ≤ lrwW r * ∏ q ∈ ordinaryChildren W r, lrwBoost q :=
    le.trans (le_mul_of_one_le_right (lrw_unit r).1.le (one_le_prod ge))
  have use (Y : Finset ℕ) (sub : Y ⊆ ordinaryChildren W r)
      (pay : 1 ≤ lrwW r * ∏ q ∈ Y, lrwBoost q) :
      lrwLeft r ≤ lrwW r * ∏ q ∈ ordinaryChildren W r, lrwBoost q :=
    (lrw_left r).2.trans (pay.trans (mul_le_mul_of_nonneg_left
      (prod_le_prod_of_subset_of_one_le sub (fun _ h => zero_le_one.trans (ge _ (sub h)))
        (fun _ h _ => ge _ h)) (lrw_unit r).1.le))
  by_cases small : r < 14000
  · rcases (lrw_rows (cover r rm small)).2.2 with unit|e|⟨_, leaf⟩|⟨dv, cert, pay⟩
    · apply easy
      rw [lrwW, unit, Nat.cast_ofNat, div_self (by norm_num : (1000000000:ℚ) ≠ 0)]
      exact (lrw_left r).2
    · subst r
      have a : 43 ∈ W := chr_child D C rm (by decide) (by decide) (by rw [shape]; decide) (by decide)
      have b : 73 ∈ W := chr_child D C rm (by decide) (by decide) (by rw [shape]; decide) (by decide)
      have s : 43 ∈ ordinaryChildren W 6277 := mem_filter.mpr ⟨a, by decide⟩
      have t : 73 ∈ ordinaryChildren W 6277 := mem_filter.mpr ⟨b, by decide⟩
      apply use {43,73} (insert_subset s (singleton_subset_iff.mpr t))
      rw [prod_insert (by decide : 43 ∉ ({73} : Finset ℕ)), prod_singleton]
      apply lrw_pair.trans
      apply mul_le_mul_of_nonneg_left _ (lrw_unit _).1.le
      exact mul_le_mul (lrw_low (cover _ a (by decide))) (lrw_low (cover _ b (by decide)))
        (by unfold lrwLow; positivity) (zero_le_one.trans (lrw_boost D C cover a))
    · have inside : r ∈ lrwD := List.mem_toFinset.mpr leaf
      exact easy (by rw [lrwLeft, if_pos inside])
    have pw := lrw_child D shape C rm dv cert
    have pm : lrwWitness r ∈ ordinaryChildren W r := mem_filter.mpr ⟨pw, dv⟩
    apply use {lrwWitness r} (singleton_subset_iff.mpr pm)
    rw [prod_singleton]
    exact lrw_single (cover _ pw (lt_of_le_of_lt cert.2.1 (by decide))) pay
  exact easy (by rw [lrw_large (le_of_not_gt small)]; exact (lrw_left r).2)

#print axioms lrw_den
#print axioms lrw_low_eq
#print axioms lrw_low
#print axioms lrw_boost
#print axioms lrw_left
#print axioms lrw_single
#print axioms lrw_step

end FiveSeedForest
