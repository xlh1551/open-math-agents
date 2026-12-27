import EremurusComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog ErmMode
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {m : ErmMode}

/-- A computable lower bound for the valuation of q+1 at odd q.
The proof checks the divisibility for every use in the table. -/
def ermPower (q : ℕ) : ℕ :=
  if 256 ∣ q+1 then 8 else if 128 ∣ q+1 then 7 else if 64 ∣ q+1 then 6
  else if 32 ∣ q+1 then 5 else if 16 ∣ q+1 then 4
  else if 8 ∣ q+1 then 3 else if 4 ∣ q+1 then 2 else 1

def ermMust (m : ErmMode) : Finset ℕ :=
  clvForced ∪ (eldForcing (ermFirst m) (ermLow m) (ermPair m)).toFinset

theorem erm_dyadic_table (m : ErmMode) :
    (∀ q ∈ ermMust m, q ≤ 24547 ∧ 2^ermPower q ∣ q+1) ∧
    61 + (ermMust m).card ≤ ermNeed m + (clvDrop (ermPair m)).card +
      ∑ q ∈ ermMust m, ermPower q := by
  cases m <;> decide +kernel

theorem erm_base_cost (D : Data n S) {A : Finset ℕ} (sub : A ⊆ clvU n S) :
    A.card ≤ ∑ q ∈ A, branchCost q := by
  rw [card_eq_sum_ones]
  apply sum_le_sum
  intro q qm
  have res := (ced_spec D (sub qm)).2
  have dv : 2^1 ∣ q+1 := by rw [pow_one]; omega
  exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp dv

/-- Every counted prime contributes one place. Charge the extra places
only on the union of the two forced sets, counting overlaps once. -/
theorem erm_small_cost (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = ermLabels m) (ha : ermLow m = true ↔ n.factorization 11 = 2)
    (hb : ermPair m = true ↔ ¬4 ∣ n.factorization 11) :
    61 ≤ ∑ q ∈ ermSmall n S, branchCost q := by
  obtain ⟨check, bound⟩ := erm_dyadic_table m
  have sub : ermMust m ⊆ ermSmall n S := by
    intro q qm
    refine mem_filter.mpr ⟨?_, (check q qm).1⟩
    rcases mem_union.mp qm with h|h
    · exact clv_forced D large h
    exact (mem_filter.mp (eld_full (i := ermFirst m) D large e ha hb (List.mem_toFinset.mp h))).1
  have pay : (∑ q ∈ ermMust m, ermPower q) ≤ ∑ q ∈ ermMust m, branchCost q :=
    sum_le_sum fun q qm => (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp (check q qm).2
  have rest := erm_base_cost D (A := ermSmall n S \ ermMust m)
    (sdiff_subset.trans (filter_subset _ _))
  have num := erm_mode D large e ha hb
  have size := card_sdiff_add_card_eq_card sub
  rw [←sum_sdiff sub]
  omega

/-- The contribution from 3 is two and the five repeated bases each
contribute at least one. The perfect-number identity uses one place. -/
theorem erm_total_cost (D : Data n S) :
    6 + (∑ q ∈ clvU n S, branchCost q) ≤ padicValNat 2 n := by
  have three : 3 ∈ ordinary n S := by
    have mem : 3 ∈ sourceForest n S 2 := by
      unfold sourceForest
      rw [canopy_seed]
      apply (arn_start D).base.inside 3 Nat.prime_three
      rw [arn_identity (arn_start D).odd]
      exact dvd_mul_right _ _
    exact (show sourceForest n S 2 ⊆ ordinary n S from filter_subset _ _) mem
  have sub : S ∪ ordinary n S ⊆ n.primeFactors := union_subset
    (fun _ h => (mem_sdiff.mp (crd_cover D h)).1) (fun _ h => (mem_filter.mp h).1)
  have dis : Disjoint S (ordinary n S) :=
    disjoint_left.mpr fun _ sm om => (mem_filter.mp om).2.2 sm
  have five : 2^5 ∣ ∏ s ∈ S, (1+s^n.factorization s) := by
    have size : S.card = 5 := by rcases D.shape with h|h <;> rw [h] <;> decide
    rw [←size, ←prod_const]
    apply prod_dvd_prod_of_dvd
    intro s sm
    have odd := Nat.odd_iff.mp (crd_odd (crd_cover D sm))
    unfold crdPower at odd
    omega
  have paid : 2^(∑ q ∈ clvU n S, branchCost q) ∣ ∏ q ∈ clvU n S, (1+q^n.factorization q) := by
    rw [←prod_pow_eq_pow_sum]
    apply prod_dvd_prod_of_dvd
    intro q qm
    apply arn_shifted_dvd D (mem_of_mem_erase qm)
    exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mpr le_rfl
  have div := prod_dvd_prod_of_subset _ _ (fun q : ℕ => 1+q^n.factorization q) sub
  rw [prod_eq_two_mul D.perfect, prod_union dis, ←mul_prod_erase (ordinary n S) _ three] at div
  apply (padicValNat_dvd_iff_le D.perfect.2.ne').mp
  apply Nat.dvd_of_mul_dvd_mul_left Nat.zero_lt_two
  apply dvd_trans _ div
  rw [pow_add, show 2 * (2^6 * 2^(∑ q ∈ clvU n S, branchCost q)) =
      2^5 * (4 * 2^(∑ q ∈ clvU n S, branchCost q)) by ring]
  exact mul_dvd_mul five (mul_dvd_mul (arn_shifted_dvd D three (by decide : 4 ∣ 3+1)) paid)

/-- Reserve 67 binary places before charging any ordinary prime above
24,547, retaining the full valuation of every remaining shift. -/
theorem erm_dyadic (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    67 + (∑ q ∈ clvU n S \ ermSmall n S, branchCost q) ≤ padicValNat 2 n := by
  have base : 61 ≤ ∑ q ∈ ermSmall n S, branchCost q := by
    rcases D.shape with e|e
    · have four := elc_four D large e
      exact erm_small_cost (m := fortyOne) D large e (by simp [ermLow]; omega) (by simp [ermPair,four])
    by_cases two : n.factorization 11 = 2
    · exact erm_small_cost (m := low) D large e (by simp [ermLow,two]) (by rw [two]; decide)
    by_cases four : 4 ∣ n.factorization 11
    · exact erm_small_cost (m := high) D large e (by simp [ermLow,two]) (by simp [ermPair,four])
    exact erm_small_cost (m := middle) D large e (by simp [ermLow,two]) (by simp [ermPair,four])
  have total := erm_total_cost D
  have sub : ermSmall n S ⊆ clvU n S := filter_subset _ _
  rw [←sum_sdiff sub] at total
  omega

theorem erm_large_count (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    67 + (clvU n S \ ermSmall n S).card ≤ padicValNat 2 n :=
  (Nat.add_le_add_left (erm_base_cost D (A := clvU n S \ ermSmall n S) sdiff_subset) 67).trans
    (erm_dyadic D large)

#print axioms erm_dyadic_table
#print axioms erm_base_cost
#print axioms erm_small_cost
#print axioms erm_total_cost
#print axioms erm_dyadic
#print axioms erm_large_count

end FiveSeedForest
