import Ambrosia53Degree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n q : ℕ} {S : Finset ℕ} {z : Σ _s : ℕ, ℕ}

theorem abx_shift (D : Data n S) (zm : z ∈ acnPairs n S) :
    acnFactor z ∣ crdPower n z.1+1 := by
  obtain ⟨sm,dm⟩ := mem_sigma.mp zm
  obtain ⟨low,pos⟩ := acn_base D sm
  rw [crdPower, ←acn_product (by omega : 1 < z.1) pos]
  exact dvd_prod_of_mem (acnValue z.1) dm

/-- Every odd prime divisor of the factor supplies a root. -/
theorem abx_root (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (zm : z ∈ acnPairs n S)
    (pr : q.Prime) (ne : q ≠ 2) (hit : q ∣ acnFactor z) : q ∈ adoRoots n S := by
  have sm := (mem_sigma.mp zm).1
  have dv := hit.trans (abx_shift D zm)
  have mem := ctn_force D pr ne (crd_cover D sm) dv
  have out : q ∉ S := fun h => euc_avoid D large shape sm h dv
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem,out⟩,z.1,sm,dv⟩

theorem abx_squarefree (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (zm : z ∈ acnPairs n S) : Squarefree (acnFactor z) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q pr sqr
  by_cases two : q = 2
  · subst q
    exact acn_four z.1 (cst_even D (mem_sigma.mp zm).1) (sqr.trans (abx_shift D zm))
  have root := abx_root D large shape zm pr two ((dvd_mul_right q q).trans sqr)
  apply acn_once D (mem_filter.mp root).1
  rw [pow_two]
  exact sqr.trans (dvd_prod_of_mem acnFactor zm)

/-- Even allowing the factor 2 in the count, there are at most
nineteen prime factors. The bound 19 * 107 < 2048 leaves room for
at least one prime divisor above 2^107. -/
theorem abx_supply (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (zm : z ∈ acnPairs n S) :
    ∃ q ∈ adoRoots n S, 2^107 < q ∧ q ∣ acnFactor z := by
  have shape := (scl_equality D large cost).1
  have four := ((trx_complete D large cost).2 at60).1
  have sqfree := abx_squarefree D large shape zm
  have sub : (acnFactor z).primeFactors ⊆ insert 2 (adoRoots n S) := by
    intro q qm
    by_cases ne : q = 2
    · exact mem_insert.mpr (Or.inl ne)
    exact mem_insert_of_mem (abx_root D large shape zm
      (Nat.prime_of_mem_primeFactors qm) ne (Nat.dvd_of_mem_primeFactors qm))
  have count : (acnFactor z).primeFactors.card ≤ 19 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (amr_roots D large cost at60) 1))
  by_contra miss
  have upper (q : ℕ) (qm : q ∈ (acnFactor z).primeFactors) : q ≤ 2^107 := by
    rcases mem_insert.mp (sub qm) with rfl | root
    · decide
    exact le_of_not_gt fun big => miss ⟨q,root,big,Nat.dvd_of_mem_primeFactors qm⟩
  apply (abx_factor D large shape four zm).not_ge
  calc
    acnFactor z = ∏ q ∈ (acnFactor z).primeFactors, q :=
      (Nat.prod_primeFactors_of_squarefree sqfree).symm
    _ ≤ ∏ _q ∈ (acnFactor z).primeFactors, 2^107 := prod_le_prod' upper
    _ = (2^107)^(acnFactor z).primeFactors.card := prod_const _
    _ ≤ (2^107)^19 := Nat.pow_le_pow_right (by positivity) count
    _ ≤ 2^2048 := by rw [← pow_mul]; exact Nat.pow_le_pow_right Nat.zero_lt_two (by decide)

#print axioms abx_shift
#print axioms abx_root
#print axioms abx_squarefree
#print axioms abx_supply

end FiveSeedForest
