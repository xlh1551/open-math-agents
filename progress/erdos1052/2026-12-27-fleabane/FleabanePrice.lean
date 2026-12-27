import FleabaneRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n p q r : ℕ} {S W : Finset ℕ}

theorem flb_den (q : ℕ) : 0 < (flbDen q : ℚ) := by
  have pos := (flb_bound q).1
  unfold flbDen
  positivity

theorem flb_low_eq (q : ℕ) :
    flbLow q = flbRate^flbExp q * ((q:ℚ)/(q+1)) / flbW q := by
  have pos : 0 < (flbScale q : ℚ) := by exact_mod_cast (flb_bound q).1
  unfold flbLow flbNum flbDen flbRate flbW
  push_cast
  rw [div_pow]
  field_simp

theorem flb_low (hit : q ∈ flxKeys) : flbLow q ≤ flbBoost q := by
  have le : flbExp q ≤ branchCost q :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp (flb_rows hit).1
  rw [flb_low_eq, flbBoost]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ flb_rate le) (by positivity)) (flb_unit q).1.le

theorem flb_boost (D : Data n S) (C : chrClosed n S W)
    (cover : ∀ q ∈ W, q < 160000 → q ∈ flxKeys) (qm : q ∈ W) : 1 ≤ flbBoost q := by
  by_cases small : q < 160000
  · have hit := cover q qm small
    apply le_trans _ (flb_low hit)
    rw [flbLow, one_le_div (flb_den q)]
    exact_mod_cast (flb_rows hit).2.1
  have big := le_of_not_gt small
  have rem := (ced_spec D (C.1 qm)).2
  have ge : 1 ≤ branchCost q :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp (by rw [pow_one]; omega)
  have rate := pow_le_pow_right₀ flb_rate ge
  rw [pow_one] at rate
  rw [flbBoost, flb_large big, div_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right rate (by positivity : 0 ≤ (q:ℚ)/(q+1)))
  rw [←mul_div_assoc, one_le_div (by positivity : (0:ℚ) < q+1), flbRate]
  have lo : (160000:ℚ) ≤ q := by exact_mod_cast big
  linarith only [lo]

theorem flb_left (q : ℕ) : 0 < flbLeft q ∧ flbLeft q ≤ 1 := by
  unfold flbLeft
  split
  · exact flb_unit q
  exact ⟨zero_lt_one, le_rfl⟩

theorem flb_single (hit : p ∈ flxKeys)
    (pay : 1000000000 * flbDen p ≤ flbScale r * flbNum p) :
    1 ≤ flbW r * flbBoost p := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (flb_low hit) (flb_unit r).1.le)
  rw [flbW, flbLow, div_mul_div_comm, one_le_div (mul_pos (by norm_num) (flb_den p))]
  exact_mod_cast pay

/-- A single recorded child suffices except at 6277, which spends two boosts.
For the unit and discounted rows the empty product suffices. -/
theorem flb_step (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (cover : ∀ q ∈ W, q < 160000 → q ∈ flxKeys) (rm : r ∈ W) :
    flbLeft r ≤ flbW r * ∏ q ∈ ordinaryChildren W r, flbBoost q := by
  have ge (q : ℕ) (h : q ∈ ordinaryChildren W r) :=
    flb_boost D C cover (mem_filter.mp h).1
  have easy (le : flbLeft r ≤ flbW r) :
      flbLeft r ≤ flbW r * ∏ q ∈ ordinaryChildren W r, flbBoost q :=
    le.trans (le_mul_of_one_le_right (flb_unit r).1.le (one_le_prod ge))
  have use (Y : Finset ℕ) (sub : Y ⊆ ordinaryChildren W r)
      (pay : 1 ≤ flbW r * ∏ q ∈ Y, flbBoost q) :
      flbLeft r ≤ flbW r * ∏ q ∈ ordinaryChildren W r, flbBoost q :=
    (flb_left r).2.trans (pay.trans (mul_le_mul_of_nonneg_left
      (prod_le_prod_of_subset_of_one_le sub (fun _ h => zero_le_one.trans (ge _ (sub h)))
        (fun _ h _ => ge _ h)) (flb_unit r).1.le))
  by_cases small : r < 160000
  · rcases (flb_rows (cover r rm small)).2.2 with unit|e|⟨_, leaf⟩|⟨dv, cert, pay⟩
    · apply easy
      rw [flbW, unit, Nat.cast_ofNat, div_self (by norm_num : (1000000000:ℚ) ≠ 0)]
      exact (flb_left r).2
    · subst r
      have a : 43 ∈ W := chr_child D C rm (by decide) (by decide) (by rw [shape]; decide) (by decide)
      have b : 73 ∈ W := chr_child D C rm (by decide) (by decide) (by rw [shape]; decide) (by decide)
      have s : 43 ∈ ordinaryChildren W 6277 := mem_filter.mpr ⟨a, by decide⟩
      have t : 73 ∈ ordinaryChildren W 6277 := mem_filter.mpr ⟨b, by decide⟩
      apply use {43,73} (insert_subset s (singleton_subset_iff.mpr t))
      rw [prod_insert (by decide : 43 ∉ ({73} : Finset ℕ)), prod_singleton]
      apply flb_pair.trans
      apply mul_le_mul_of_nonneg_left _ (flb_unit _).1.le
      exact mul_le_mul (flb_low (cover _ a (by decide))) (flb_low (cover _ b (by decide)))
        (by unfold flbLow; positivity) (zero_le_one.trans (flb_boost D C cover a))
    · have inside : r ∈ flbD := List.mem_toFinset.mpr leaf
      exact easy (by rw [flbLeft, if_pos inside])
    have pw := flb_child D shape C rm dv cert
    have pm : flbWitness r ∈ ordinaryChildren W r := mem_filter.mpr ⟨pw, dv⟩
    apply use {flbWitness r} (singleton_subset_iff.mpr pm)
    rw [prod_singleton]
    exact flb_single (cover _ pw (lt_of_le_of_lt cert.2.1 (by decide))) pay
  exact easy (by rw [flb_large (le_of_not_gt small)]; exact (flb_left r).2)

#print axioms flb_den
#print axioms flb_low_eq
#print axioms flb_low
#print axioms flb_boost
#print axioms flb_left
#print axioms flb_single
#print axioms flb_step

end FiveSeedForest
