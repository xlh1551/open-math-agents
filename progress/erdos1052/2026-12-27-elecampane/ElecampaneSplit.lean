import CosmosUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {a : Bool}

/-- Whenever the exponent at 11 is twice an odd number, the forced
chain through 61 and 31 contributes the same fixed ratio. -/
theorem elc_pair (D : Data n S) (hb : ¬4 ∣ n.factorization 11) :
    arnRatio (clvU n S) = cinPair true * arnRatio (clvV n S true) := by
  obtain ⟨_, mid, last, _⟩ := ctn_chain D hb
  have out : 31 ∉ S ∧ 61 ∉ S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have sub : clvDrop true ⊆ clvU n S :=
    insert_subset (mem_erase.mpr ⟨by decide, mem_filter.mpr
      ⟨(mem_sdiff.mp last).1, by decide, out.1⟩⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨by decide, mem_filter.mpr
        ⟨(mem_sdiff.mp mid).1, by decide, out.2⟩⟩))
  have val : arnRatio (clvDrop true) = cinPair true := by
    norm_num [clvDrop, cinPair, arnRatio]
  rw [←val, mul_comm]
  exact (prod_sdiff (f := fun r : ℕ => (r:ℚ)/(r+1)) sub).symm

theorem elc_closed (D : Data n S) (hb : ¬4 ∣ n.factorization 11) :
    chrClosed n S (clvV n S true) := by
  obtain ⟨first, mid, _, x61, _⟩ := ctn_chain D hb
  refine ⟨sdiff_subset, ?_⟩
  intro r rm p pm dv
  obtain ⟨here, away⟩ := mem_sdiff.mp rm
  obtain ⟨pn, ne, out⟩ := mem_filter.mp (mem_of_mem_erase pm)
  have ro := mem_of_mem_erase here
  have rn := (mem_filter.mp ro).1
  have shifted := arn_shifted_dvd D ro dv
  refine mem_sdiff.mpr ⟨pm, ?_⟩
  change r ∉ ({31,61} : Finset ℕ) at away
  change p ∉ ({31,61} : Finset ℕ)
  intro h
  rcases mem_insert.mp h with rfl|last
  · have not61 : r ≠ 61 := fun e => away (mem_insert_of_mem (mem_singleton.mpr e))
    have hit : 31 ∣ 1+61^n.factorization 61 := by
      rw [Nat.add_comm 1, ←crdPower, x61]
      decide
    exact separated D rn (mem_sdiff.mp mid).1 not61 (Nat.prime_of_mem_primeFactors pn)
      ne out shifted hit
  have e : p = 61 := mem_singleton.mp last
  subst p
  have s11 : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have not11 : r ≠ 11 := fun e => (mem_filter.mp ro).2.2 (e.symm ▸ s11)
  have hit : 61 ∣ 1+11^n.factorization 11 := by
    rw [Nat.add_comm 1, ←crdPower]
    by_contra miss
    exact hb (cst_lift (cst_even D s11) (by decide : 61 ∣ 11^2+1) miss)
  exact separated D rn (mem_sdiff.mp first).1 not11 (Nat.prime_of_mem_primeFactors pn)
    ne out shifted hit

def elcU (a : Bool) : ℚ :=
  (2/3:ℚ) * (1+1/2^17) * ((1+1/11^csmExp a) * (1+1/17^8)^4)

/-- Upper comparison with the two smallest possible exponents, 2 and 6.
No hypothesis on the cost of the binary forest is needed. -/
theorem elc_upper (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hb : ¬4 ∣ n.factorization 11) (ha : a = true ↔ n.factorization 11 = 2) :
    arnRatio (clvU n S) ≤ elcU a := by
  have sm : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  have lo : csmExp a ≤ n.factorization 11 := by
    unfold csmExp
    split_ifs with on
    · exact (ha.mp on).ge
    have ne := mt ha.mpr on
    have even := cst_even D sm
    omega
  have le : (2:ℚ)^17 ≤ 2^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) large
  have dyadic : 1+(1:ℚ)/2^padicValNat 2 n ≤ 1+1/2^17 :=
    add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) le)
  rw [clv_split D, cin_identity D, elcU]
  exact mul_le_mul (mul_le_mul_of_nonneg_left dyadic (by norm_num))
    (csm_repeated D large lo) (prod_nonneg fun _ _ => by unfold cinGain; positivity)
    (by positivity)

#print axioms elc_pair
#print axioms elc_closed
#print axioms elc_upper

end FiveSeedForest
