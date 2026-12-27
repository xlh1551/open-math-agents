import Hibiscus41Weights

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n p q r : ℕ} {S W : Finset ℕ}

theorem hbw_den (q : ℕ) : 0 < (hbwDen q : ℚ) := by
  have pos := (hbw_bound q).1
  unfold hbwDen
  positivity

theorem hbw_low_eq (q : ℕ) :
    hbwLow q = hbwRate^hbwExp q * ((q:ℚ)/(q+1)) / hbwW q := by
  have pos : 0 < (hbwScale q : ℚ) := by exact_mod_cast (hbw_bound q).1
  unfold hbwLow hbwNum hbwDen hbwRate hbwW
  push_cast
  rw [div_pow]
  field_simp

theorem hbw_low (hit : q ∈ hbsKeys) : hbwLow q ≤ hbwBoost q := by
  have le : hbwExp q ≤ branchCost q :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp (hbw_rows hit).1
  rw [hbw_low_eq, hbwBoost]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbw_rate le) (by positivity)) (hbw_unit q).1.le

theorem hbw_boost (D : Data n S) (C : chrClosed n S W)
    (cover : ∀ q ∈ W, q < 36000 → q ∈ hbsKeys) (qm : q ∈ W) : 1 ≤ hbwBoost q := by
  by_cases small : q < 36000
  · have hit := cover q qm small
    apply le_trans _ (hbw_low hit)
    rw [hbwLow, one_le_div (hbw_den q)]
    exact_mod_cast (hbw_rows hit).2.1
  have big := le_of_not_gt small
  have rem := (ced_spec D (C.1 qm)).2
  have ge : 1 ≤ branchCost q :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp (by rw [pow_one]; omega)
  have rate := pow_le_pow_right₀ hbw_rate ge
  rw [pow_one] at rate
  rw [hbwBoost, hbw_large big, div_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right rate (by positivity : 0 ≤ (q:ℚ)/(q+1)))
  rw [←mul_div_assoc, one_le_div (by positivity : (0:ℚ) < q+1), hbwRate]
  have lo : (36000:ℚ) ≤ q := by exact_mod_cast big
  linarith only [lo]

theorem hbw_left (q : ℕ) : 0 < hbwLeft q ∧ hbwLeft q ≤ 1 := by
  unfold hbwLeft
  split
  · exact hbw_unit q
  exact ⟨zero_lt_one, le_rfl⟩

theorem hbw_single (hit : p ∈ hbsKeys)
    (pay : 1000000000 * hbwDen p ≤ hbwScale r * hbwNum p) :
    1 ≤ hbwW r * hbwBoost p := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hbw_low hit) (hbw_unit r).1.le)
  rw [hbwW, hbwLow, div_mul_div_comm, one_le_div (mul_pos (by norm_num) (hbw_den p))]
  exact_mod_cast pay

/-- A single recorded child suffices except at 6277, which spends two boosts.
For the unit and discounted rows the empty product suffices. -/
theorem hbw_step (D : Data n S) (shape : S = crlLabels 41) (C : chrClosed n S W)
    (cover : ∀ q ∈ W, q < 36000 → q ∈ hbsKeys) (rm : r ∈ W) :
    hbwLeft r ≤ hbwW r * ∏ q ∈ ordinaryChildren W r, hbwBoost q := by
  have ge (q : ℕ) (h : q ∈ ordinaryChildren W r) :=
    hbw_boost D C cover (mem_filter.mp h).1
  have easy (le : hbwLeft r ≤ hbwW r) :
      hbwLeft r ≤ hbwW r * ∏ q ∈ ordinaryChildren W r, hbwBoost q :=
    le.trans (le_mul_of_one_le_right (hbw_unit r).1.le (one_le_prod ge))
  have use (Y : Finset ℕ) (sub : Y ⊆ ordinaryChildren W r)
      (pay : 1 ≤ hbwW r * ∏ q ∈ Y, hbwBoost q) :
      hbwLeft r ≤ hbwW r * ∏ q ∈ ordinaryChildren W r, hbwBoost q :=
    (hbw_left r).2.trans (pay.trans (mul_le_mul_of_nonneg_left
      (prod_le_prod_of_subset_of_one_le sub (fun _ h => zero_le_one.trans (ge _ (sub h)))
        (fun _ h _ => ge _ h)) (hbw_unit r).1.le))
  by_cases small : r < 36000
  · rcases (hbw_rows (cover r rm small)).2.2 with unit|e|⟨_, leaf⟩|⟨dv, cert, pay⟩
    · apply easy
      rw [hbwW, unit, Nat.cast_ofNat, div_self (by norm_num : (1000000000:ℚ) ≠ 0)]
      exact (hbw_left r).2
    · subst r
      have a : 43 ∈ W := chr_child D C rm (by decide) (by decide) (by rw [shape]; decide) (by decide)
      have b : 73 ∈ W := chr_child D C rm (by decide) (by decide) (by rw [shape]; decide) (by decide)
      have s : 43 ∈ ordinaryChildren W 6277 := mem_filter.mpr ⟨a, by decide⟩
      have t : 73 ∈ ordinaryChildren W 6277 := mem_filter.mpr ⟨b, by decide⟩
      apply use {43,73} (insert_subset s (singleton_subset_iff.mpr t))
      rw [prod_insert (by decide : 43 ∉ ({73} : Finset ℕ)), prod_singleton]
      apply hbw_pair.trans
      apply mul_le_mul_of_nonneg_left _ (hbw_unit _).1.le
      exact mul_le_mul (hbw_low (cover _ a (by decide))) (hbw_low (cover _ b (by decide)))
        (by unfold hbwLow; positivity) (zero_le_one.trans (hbw_boost D C cover a))
    · have inside : r ∈ hbwD := List.mem_toFinset.mpr leaf
      exact easy (by rw [hbwLeft, if_pos inside])
    have pw := hbw_child D shape C rm dv cert
    have pm : hbwWitness r ∈ ordinaryChildren W r := mem_filter.mpr ⟨pw, dv⟩
    apply use {hbwWitness r} (singleton_subset_iff.mpr pm)
    rw [prod_singleton]
    exact hbw_single (cover _ pw (lt_of_le_of_lt cert.2.1 (by decide))) pay
  exact easy (by rw [hbw_large (le_of_not_gt small)]; exact (hbw_left r).2)

#print axioms hbw_den
#print axioms hbw_low_eq
#print axioms hbw_low
#print axioms hbw_boost
#print axioms hbw_left
#print axioms hbw_single
#print axioms hbw_step

end FiveSeedForest
