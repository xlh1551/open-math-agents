import Angelica53Dyadic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

noncomputable def angHigh (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (kdnOutside n S false).filter fun p => 2^107 ≤ p

variable {n s t q x : ℕ} {S : Finset ℕ}

/-- The 55 ordinary primes allowed by the budget and six fixed
labels cover all the factors of the shift. Ordinary children already
occur without multiplicity. -/
theorem ang_parent (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ kdnOutside n S false)
    (labels : ∀ p ∈ insert 2 (crlLabels 53), ¬p^2 ∣ q+1) :
    Squarefree (q+1) ∧ (q+1).primeFactors.card ≤ 61 := by
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have cover (p : ℕ) (pr : p.Prime) (hit : p ∣ q+1) :
      p ∈ insert 2 (crlLabels 53) ∨ p ∈ kdnOutside n S false := by
    by_cases two : p = 2
    · exact Or.inl (mem_insert.mpr (Or.inl two))
    by_cases base : p ∈ S
    · exact Or.inl (mem_insert_of_mem (shape ▸ base))
    exact Or.inr (lvd_child D ha hb qm pr two base hit).1
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pr sq
    rcases cover p pr ((dvd_mul_right p p).trans sq) with label|child
    · exact labels p label (by simpa only [pow_two] using sq)
    exact lvd_once D ha hb qm child (by simpa only [pow_two] using sq)
  have total : (kdnOutside n S false).card ≤ 55 := by
    have paid := kdn_budget D hb (X := ∅) (empty_subset _)
    simp [at60] at paid
    omega
  have sub : (q+1).primeFactors ⊆ insert 2 (crlLabels 53) ∪ kdnOutside n S false := by
    intro p pm
    exact mem_union.mpr (cover p (Nat.prime_of_mem_primeFactors pm)
      (Nat.dvd_of_mem_primeFactors pm))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (by decide : (insert 2 (crlLabels 53)).card ≤ 6) total))

#print axioms ang_parent

theorem ang_extract (sq : Squarefree x) (count : x.primeFactors.card ≤ 61)
    (width : (2^107)^61 < x) :
    ∃ r ∈ x.primeFactors, 2^107 ≤ r := by
  by_contra miss
  have small (r : ℕ) (rm : r ∈ x.primeFactors) : r ≤ 2^107 :=
    le_of_not_gt fun gt => miss ⟨r,rm,gt.le⟩
  apply width.not_ge
  calc
    x = ∏ r ∈ x.primeFactors, r := (Nat.prod_primeFactors_of_squarefree sq).symm
    _ ≤ ∏ _r ∈ x.primeFactors, 2^107 := prod_le_prod' small
    _ = (2^107)^x.primeFactors.card := prod_const _
    _ ≤ (2^107)^61 := Nat.pow_le_pow_right (by positivity) count

#print axioms ang_extract

/-- A dyadic factor with only one odd prime divisor forces a large
ordinary child of that prime. -/
theorem ang_child (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ kdnOutside n S false) (sm : s ∈ angBases)
    (lo : 12 ≤ t) (hi : t < 28) (eq : s^(2^t)+1 = 2*q) :
    ∃ r ∈ angHigh n S, r ∣ q+1 := by
  obtain ⟨sq,count⟩ := ang_parent D large cost at60 qm (ang_labels sm lo hi eq)
  obtain ⟨r,rm,big⟩ := ang_extract sq count (ang_width sm lo eq)
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have away : r ∉ S := by
    rw [shape]
    simp only [crlLabels, mem_insert, mem_singleton]
    omega
  have hit := Nat.dvd_of_mem_primeFactors rm
  have child := (lvd_child D ha hb qm (Nat.prime_of_mem_primeFactors rm)
    (by omega) away hit).1
  exact ⟨r,mem_filter.mpr ⟨child,big⟩,hit⟩

#print axioms ang_child

end FiveSeedForest
