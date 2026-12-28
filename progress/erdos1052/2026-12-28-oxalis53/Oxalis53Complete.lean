import Oxalis53Generate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n p w lo top c : ℕ} {b : Bool} {S Y : Finset ℕ} {J : List ℕ}

def oxsPrimes (J : List ℕ) : List ℕ :=
  ([11,17,19,53,79] ++ J.reverse).insertionSort (· ≤ ·)

theorem oxs_sorted (J : List ℕ) : (oxsPrimes J).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort (· ≤ ·) _

theorem oxs_mem {q : ℕ} (mem : q ∈ crlLabels 53 ∪ J.toFinset) :
    q ∈ oxsPrimes J := by
  unfold oxsPrimes
  apply (List.perm_insertionSort _ _).mem_iff.mpr
  simpa [crlLabels] using mem

/-- Removing the exact dyadic part leaves only the five support primes
and available ordinary children. A repeated factor must be on the support. -/
theorem oxs_cover (D : Data n S) (shape : S = crlLabels 53)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (step : orrStep (kdnOutside n S b) Y J.toFinset S lo top c p)
    (eq : p+1 = 2^branchCost p*w) :
    oxsCover w (oxsPrimes J) := by
  have odd : ¬2 ∣ w := by
    intro even
    have extra : 2^(branchCost p+1) ∣ p+1 := by
      rw [eq, pow_succ]
      exact mul_dvd_mul_left _ even
    have no : branchCost p+1 ≤ branchCost p := (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mp extra
    omega
  obtain ⟨pm,_,_,_,_,_,_,_,factors⟩ := step
  have dw : w ∣ p+1 := by rw [eq]; exact dvd_mul_left _ _
  intro q pr dv
  have ne : q ≠ 2 := fun e => odd (e ▸ dv)
  have divides := dv.trans dw
  have member := factors (Nat.mem_primeFactors.mpr ⟨pr,divides,Nat.succ_ne_zero p⟩)
  have present := (mem_insert.mp member).resolve_left ne
  rw [shape] at present
  refine ⟨oxs_mem present, ?_⟩
  intro square
  by_cases supp : q ∈ S
  · have labels : ∀ s ∈ crlLabels 53, oxsRepeat s = true := by decide +kernel
    exact labels q (shape ▸ supp)
  have qm := (lvd_child D ha hb (mem_sdiff.mp pm).1 pr ne supp divides).1
  exact (lvd_once D ha hb (mem_sdiff.mp pm).1 qm (square.trans dw)).elim

def oxsVisit (test : ℕ → ℕ → Bool) (J : List ℕ) : OrrVisit :=
  fun lo top c => oxsAll test lo top c (oxsPrimes J)

/-- For any verified interval step the generator reaches the exact
exponent and shift. The caller may apply primality filters at that point. -/
theorem oxs_complete (D : Data n S) (shape : S = crlLabels 53)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (step : orrStep (kdnOutside n S b) Y J.toFinset S lo top c p)
    {test : ℕ → ℕ → Bool} (ok : oxsVisit test J lo top c = true) :
    test (branchCost p) (p+1) = true := by
  have dvd : 2^branchCost p ∣ p+1 :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mpr le_rfl
  obtain ⟨w,eq⟩ := dvd
  have cover := oxs_cover D shape ha hb step eq
  obtain ⟨_,_,low,high,_,_,pos,budget,_⟩ := step
  have bottom : lo < p+1 := Nat.lt_succ_of_le low
  rw [eq] at bottom high ⊢
  exact oxs_all (oxs_sorted J) cover pos budget bottom high ok

#print axioms oxs_sorted
#print axioms oxs_mem
#print axioms oxs_cover
#print axioms oxs_complete

end FiveSeedForest
