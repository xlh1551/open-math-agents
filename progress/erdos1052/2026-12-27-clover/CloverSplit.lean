import CloverUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r : ℕ} {S : Finset ℕ} {a : Bool}

def clvDrop (a : Bool) : Finset ℕ := if a then {31,61} else ∅
def clvSkip (a : Bool) : Finset ℕ := if a then {31,241,967} else ∅

noncomputable def clvV (n : ℕ) (S : Finset ℕ) (a : Bool) := clvU n S \ clvDrop a

theorem clv_shifts (D : Data n S) (qm : q ∈ clvU n S) (rm : r ∈ clvU n S) (ne : q ≠ r) :
    (q+1)*(r+1) ∣ 2*n := by
  have qn := (mem_filter.mp (mem_of_mem_erase qm)).1
  have rn := (mem_filter.mp (mem_of_mem_erase rm)).1
  have sub : ({q,r} : Finset ℕ) ⊆ n.primeFactors :=
    insert_subset qn (singleton_subset_iff.mpr rn)
  have prod : (∏ p ∈ n.primeFactors, (1 + p^n.factorization p)) = 2*n :=
    prod_eq_two_mul D.perfect
  have hit := prod_dvd_prod_of_subset _ _ (fun p : ℕ => 1+p^n.factorization p) sub
  rw [prod, prod_insert (by simpa using ne : q ∉ ({r} : Finset ℕ)), prod_singleton] at hit
  exact (mul_dvd_mul (arn_shifted_dvd D (mem_of_mem_erase qm) (dvd_refl _))
    (arn_shifted_dvd D (mem_of_mem_erase rm) (dvd_refl _))).trans hit

/-- At exponent two, the shift at 43 leaves at most one factor of 11
in any other ordinary shift. -/
theorem clv_eleven (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (eq : n.factorization 11 = 2) (qm : q ∈ clvU n S) (ne : q ≠ 43) : ¬11^2 ∣ q+1 := by
  intro dv
  have hit : 43 ∈ clvU n S := (mem_filter.mp (clv_first D large (q := 43) (by decide))).1
  have triple : 11^3 ∣ 2*n :=
    (mul_dvd_mul dv (by decide : 11 ∣ 43+1)).trans (clv_shifts D qm hit ne)
  have pow := (show Nat.Coprime (11^3) 2 by decide).dvd_of_dvd_mul_left triple
  have lo := ((show Nat.Prime 11 by norm_num).pow_dvd_iff_le_factorization D.perfect.2.ne').mp pow
  omega

theorem clv_pair (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2) :
    clvDrop a ⊆ clvU n S ∧ arnRatio (clvU n S) = cinPair a * arnRatio (clvV n S a) := by
  have sub : clvDrop a ⊆ clvU n S := by
    unfold clvDrop
    split_ifs with on
    · obtain ⟨_, mid, last, _⟩ := ctn_chain D (by rw [ha.mp on]; decide)
      have out : 31 ∉ S ∧ 61 ∉ S := by rcases D.shape with h|h <;> rw [h] <;> decide
      exact insert_subset (mem_erase.mpr ⟨by decide, mem_filter.mpr
        ⟨(mem_sdiff.mp last).1, by decide, out.1⟩⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨by decide, mem_filter.mpr
          ⟨(mem_sdiff.mp mid).1, by decide, out.2⟩⟩))
    exact empty_subset _
  have val : arnRatio (clvDrop a) = cinPair a := by
    cases a <;> norm_num [clvDrop, cinPair, arnRatio]
  refine ⟨sub, ?_⟩
  rw [←val, mul_comm]
  exact (prod_sdiff (f := fun r : ℕ => (r:ℚ)/(r+1)) sub).symm

theorem clv_closed (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2) :
    chrClosed n S (clvV n S a) := by
  refine ⟨sdiff_subset, ?_⟩
  intro r rm p pm dv
  obtain ⟨here, away⟩ := mem_sdiff.mp rm
  obtain ⟨pn, ne, out⟩ := mem_filter.mp (mem_of_mem_erase pm)
  have ro := mem_of_mem_erase here
  have rn := (mem_filter.mp ro).1
  have shifted := arn_shifted_dvd D ro dv
  refine mem_sdiff.mpr ⟨pm, ?_⟩
  unfold clvDrop at away ⊢
  split_ifs with on
  · obtain ⟨first, mid, _, x61, _⟩ := ctn_chain D (by rw [ha.mp on]; decide)
    intro h
    rcases mem_insert.mp h with rfl|last
    · rw [if_pos on] at away
      have not61 : r ≠ 61 := fun e => away (mem_insert_of_mem (mem_singleton.mpr e))
      have hit : 31 ∣ 1+61^n.factorization 61 := by
        rw [Nat.add_comm 1, ←crdPower, x61]
        decide
      exact separated D rn (mem_sdiff.mp mid).1 not61 (Nat.prime_of_mem_primeFactors pn)
        ne out shifted hit
    have e : p = 61 := mem_singleton.mp last
    subst p
    have s11 : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
    have not11 : r ≠ 11 := fun e => (mem_filter.mp ro).2.2 (e.symm ▸ s11)
    have hit : 61 ∣ 1+11^n.factorization 11 := by rw [ha.mp on]; decide
    exact separated D rn (mem_sdiff.mp first).1 not11 (Nat.prime_of_mem_primeFactors pn)
      ne out shifted hit
  exact notMem_empty _

theorem clv_skip (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) :
    clvSkip a ⊆ clvZ S ∧ Disjoint (clvSkip a) (arn_terminals (clvV n S a)) := by
  constructor
  · unfold clvSkip clvZ clvList citSelect
    split_ifs <;> decide +kernel
  apply disjoint_left.mpr
  intro q skipped leaf
  obtain ⟨here, away⟩ := mem_sdiff.mp (mem_filter.mp leaf).1
  unfold clvSkip at skipped
  unfold clvDrop at away
  split_ifs at skipped away with on
  · simp only [mem_insert, mem_singleton] at skipped
    rcases skipped with rfl|rfl|rfl
    · exact away (by decide)
    · exact clv_eleven D large (ha.mp on) here (by decide) (by decide)
    exact clv_eleven D large (ha.mp on) here (by decide) (by decide)
  exact notMem_empty _ skipped

#print axioms clv_shifts
#print axioms clv_eleven
#print axioms clv_pair
#print axioms clv_closed
#print axioms clv_skip

end FiveSeedForest
