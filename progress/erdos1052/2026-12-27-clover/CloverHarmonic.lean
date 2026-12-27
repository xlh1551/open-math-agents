import CitrusComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S F A E : Finset ℕ}

/-- Sift a finite divisor-closed family supported on A. Only 1 can survive. -/
theorem clv_sift (closed : AlyClosed F) (pr : ∀ p ∈ A, p.Prime)
    (supp : ∀ y ∈ F, y.primeFactors ⊆ A) :
    (∑ y ∈ F, (1:ℚ)/y) * (∏ p ∈ A, (1-(1:ℚ)/p)) ≤ 1 := by
  let survivors (T : Finset ℕ) := F.filter fun y => ∀ p ∈ T, ¬p ∣ y
  have step (T : Finset ℕ) (sub : T ⊆ A) :
      (∑ y ∈ F, (1:ℚ)/y) * (∏ p ∈ T, (1-(1:ℚ)/p)) ≤ ∑ y ∈ survivors T, (1:ℚ)/y := by
    induction T using Finset.induction_on with
    | empty => simp [survivors]
    | @insert p T hp ih =>
      have pp := pr p (sub (mem_insert_self _ _))
      have prior := ih (fun _ h => sub (mem_insert_of_mem h))
      have good : AlyClosed (survivors T) := by
        intro y hy
        obtain ⟨ym, ok⟩ := mem_filter.mp hy
        refine ⟨(closed y ym).1, ?_⟩
        intro z zp dv
        exact mem_filter.mpr ⟨(closed y ym).2 z zp dv, fun q hq qz => ok q hq (qz.trans dv)⟩
      have cost := aly_multiple good pp.pos
      have split := sum_filter_add_sum_filter_not (survivors T) (fun y => p ∣ y) (fun y => (1:ℚ)/y)
      have eq : survivors (insert p T) = (survivors T).filter (fun y => ¬p ∣ y) := by
        ext y
        simp only [survivors, mem_filter, forall_mem_insert]
        tauto
      have low : (1:ℚ) ≤ p := by exact_mod_cast pp.pos
      have nn : (0:ℚ) ≤ 1-1/p :=
        sub_nonneg.mpr ((one_div_le_one_div_of_le (by norm_num) low).trans (by norm_num))
      rw [prod_insert hp, eq, mul_comm (1-1/(p:ℚ)), ←mul_assoc]
      apply (mul_le_mul_of_nonneg_right prior nn).trans
      linarith only [cost, split]
  have one : survivors A ⊆ {1} := by
    intro y hy
    obtain ⟨ym, ok⟩ := mem_filter.mp hy
    apply mem_singleton.mpr
    by_contra ne
    obtain ⟨p, pp, dv⟩ := Nat.exists_prime_and_dvd ne
    exact ok p (supp y ym (pp.mem_primeFactors dv (closed y ym).1.ne')) dv
  apply (step A Subset.rfl).trans
  apply (sum_le_sum_of_subset_of_nonneg (f := fun y : ℕ => (1:ℚ)/y) one
    (fun _ _ _ => by positivity)).trans
  norm_num

/-- The finite Euler bound for any odd prime support. Enlarge only by the
positive divisors of entries already present. -/
theorem clv_even (odd : 2 ∉ S) (pr : ∀ p ∈ S, p.Prime)
    (good : ∀ y ∈ E, 0 < y ∧ 2 ∣ y ∧ y.primeFactors ⊆ insert 2 S) :
    (∑ y ∈ E, (1:ℚ)/y) ≤ ∏ s ∈ S, (s:ℚ)/(s-1) := by
  let F := E.biUnion Nat.divisors
  have closed : AlyClosed F := by
    intro y ym
    obtain ⟨x, xm, yx⟩ := mem_biUnion.mp ym
    obtain ⟨dv, nz⟩ := Nat.mem_divisors.mp yx
    refine ⟨Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero nz), ?_⟩
    intro z _ dz
    exact mem_biUnion.mpr ⟨x, xm, Nat.mem_divisors.mpr ⟨dz.trans dv, nz⟩⟩
  have supp (y : ℕ) (ym : y ∈ F) : y.primeFactors ⊆ insert 2 S := by
    obtain ⟨x, xm, yx⟩ := mem_biUnion.mp ym
    obtain ⟨dv, nz⟩ := Nat.mem_divisors.mp yx
    exact (Nat.primeFactors_mono dv nz).trans (good x xm).2.2
  have inc : E ⊆ F.filter fun y => 2 ∣ y := by
    intro y ym
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y, ym,
      Nat.mem_divisors.mpr ⟨dvd_refl _, (good y ym).1.ne'⟩⟩, (good y ym).2.1⟩
  have full : ∀ p ∈ insert 2 S, p.Prime := by
    intro p pm
    rcases mem_insert.mp pm with rfl|sm
    · exact Nat.prime_two
    exact pr p sm
  have sieve := clv_sift closed full supp
  have pos : 0 < ∏ p ∈ insert 2 S, (1-(1:ℚ)/p) := by
    apply prod_pos
    intro p pm
    have low : (1:ℚ) < p := by exact_mod_cast (full p pm).one_lt
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr low)
  have cancel : (∏ p ∈ insert 2 S, (1-(1:ℚ)/p)) * (∏ s ∈ S, (s:ℚ)/(s-1)) = (1:ℚ)/2 := by
    rw [prod_insert odd, mul_assoc, ←prod_mul_distrib]
    have each (s : ℕ) (sm : s ∈ S) : (1-(1:ℚ)/s) * ((s:ℚ)/(s-1)) = 1 := by
      have low : (1:ℚ) < s := by exact_mod_cast (pr s sm).one_lt
      have nz : (s:ℚ)-1 ≠ 0 := (sub_pos.mpr low).ne'
      field_simp
    rw [prod_eq_one each]
    norm_num
  apply (sum_le_sum_of_subset_of_nonneg (f := fun y : ℕ => (1:ℚ)/y) inc
    (fun _ _ _ => by positivity)).trans
  apply (aly_multiple closed (by decide : 0 < 2)).trans
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [cancel, Nat.cast_ofNat]
  linarith only [sieve]

theorem clv_harmonic (D : Data n S)
    (good : ∀ y ∈ E, 0 < y ∧ 2 ∣ y ∧ y.primeFactors ⊆ insert 2 S) :
    (∑ y ∈ E, (1:ℚ)/y) ≤ ∏ s ∈ S, (s:ℚ)/(s-1) := by
  have shape : 2 ∉ S ∧ ∀ p ∈ S, p.Prime := by
    rcases D.shape with e|e <;> rw [e] <;> decide
  exact clv_even shape.1 shape.2 good

#print axioms clv_sift
#print axioms clv_even
#print axioms clv_harmonic

end FiveSeedForest
