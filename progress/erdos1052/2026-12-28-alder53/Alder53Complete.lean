import Alder53Classes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

/-- Enumerate the available ordinary factors outside the fixed table.
Only the five repeated bases are allowed to occur more than once. -/
def aldOuter (J B : List ℕ) : List ℕ :=
  (J.filter fun q => decide (q ∉ B)).insertionSort (· ≤ ·)

/-- A table can include more ordinary primes than the current branch.
Check that none of its unavailable entries divides the chosen value. -/
def aldAvailable (J B : List ℕ) (z : ℕ) : Bool :=
  B.all fun q => decide (q ∈ J ∨ ¬q ∣ z)

variable {w q : ℕ} {J B U V : List ℕ}

theorem ald_sorted (J B : List ℕ) : (aldOuter J B).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort (· ≤ ·) _

theorem ald_member (mem : q ∈ oxsPrimes J) : q ∈ crlLabels 53 ∪ J.toFinset := by
  unfold oxsPrimes at mem
  have m : q ∈ [11,17,19,53,79] ++ J.reverse :=
    (List.perm_insertionSort (· ≤ ·) _).mem_iff.mp mem
  simpa [crlLabels] using m

/-- Split a product by assigning each prime factor to one of two lists.
Membership is all that is needed for this part of the argument. -/
theorem ald_factor (wp : 0 < w) (source : ∀ p : ℕ, p.Prime → p ∣ w → p ∈ U ∨ p ∈ V) :
    ∃ v z : ℕ, w = v*z ∧ (∀ p : ℕ, p.Prime → p ∣ v → p ∈ U) ∧
      ∀ p : ℕ, p.Prime → p ∣ z → p ∈ V := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases unit : w = 1
    · exact ⟨1, 1, by simp [unit], fun _ pr dv => (pr.not_dvd_one dv).elim,
        fun _ pr dv => (pr.not_dvd_one dv).elim⟩
    obtain ⟨q, pr, dv⟩ := Nat.exists_prime_and_dvd unit
    have whereQ := source q pr dv
    obtain ⟨r, eq⟩ := dv
    have rp : 0 < r := Nat.pos_of_ne_zero fun zero => by rw [eq,zero,mul_zero] at wp; omega
    have lt : r < w := by
      rw [eq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right pr.one_lt rp
    have rwdiv : r ∣ w := by rw [eq]; exact dvd_mul_left _ _
    obtain ⟨v,z,split,left,right⟩ := ih r lt rp fun p pp hit => source p pp (hit.trans rwdiv)
    rcases whereQ with used|listed
    · refine ⟨q*v, z, by rw [eq, split, mul_assoc], ?_, right⟩
      intro p pp hit
      rcases pp.dvd_mul.mp hit with first|rest
      · rwa [(Nat.prime_dvd_prime_iff_eq pp pr).mp first]
      exact left p pp rest
    refine ⟨v, q*z, by rw [eq, split, mul_left_comm], left, ?_⟩
    intro p pp hit
    rcases pp.dvd_mul.mp hit with first|rest
    · rwa [(Nat.prime_dvd_prime_iff_eq pp pr).mp first]
    exact right p pp rest

/-- Every covered odd part has a valid outer product and a valid table
factor. Both inherit the restriction against repeated ordinary factors.
All fixed primes actually used by the table factor are available. -/
theorem ald_split (wp : 0 < w) (cover : oxsCover w (oxsPrimes J))
    (base : ∀ q ∈ B, q.Prime ∧ q ∉ crlLabels 53) :
    ∃ v z : ℕ, w = v*z ∧ 0 < v ∧ 0 < z ∧ oxsCover v (aldOuter J B) ∧
      oxsCover z (oxsPrimes B) ∧ aldAvailable J B z = true := by
  have source (p : ℕ) (pr : p.Prime) (dv : p ∣ w) :
      p ∈ aldOuter J B ∨ p ∈ oxsPrimes B := by
    rcases mem_union.mp (ald_member (cover p pr dv).1) with sm|jm
    · exact Or.inr (oxs_mem (mem_union.mpr (Or.inl sm)))
    by_cases inB : p ∈ B
    · exact Or.inr (oxs_mem (mem_union.mpr (Or.inr (List.mem_toFinset.mpr inB))))
    left
    unfold aldOuter
    apply (List.perm_insertionSort _ _).mem_iff.mpr
    exact List.mem_filter.mpr ⟨List.mem_toFinset.mp jm, decide_eq_true inB⟩
  obtain ⟨v,z,eq,left,right⟩ := ald_factor wp source
  have vd : v ∣ w := ⟨z,eq⟩
  have zd : z ∣ w := ⟨v,eq.trans (mul_comm v z)⟩
  have vp : 0 < v := Nat.pos_of_ne_zero fun zero => by rw [eq,zero,zero_mul] at wp; omega
  have zp : 0 < z := Nat.pos_of_ne_zero fun zero => by rw [eq,zero,mul_zero] at wp; omega
  refine ⟨v,z,eq,vp,zp,?_,?_,?_⟩
  · exact fun p pp dv => ⟨left p pp dv, fun sq => (cover p pp (dv.trans vd)).2 (sq.trans vd)⟩
  · exact fun p pp dv => ⟨right p pp dv, fun sq => (cover p pp (dv.trans zd)).2 (sq.trans zd)⟩
  apply List.all_eq_true.mpr
  intro p pm
  apply decide_eq_true
  by_cases dv : p ∣ z
  · have m := ald_member (cover p (base p pm).1 (dv.trans zd)).1
    exact Or.inl (List.mem_toFinset.mp ((mem_union.mp m).resolve_left (base p pm).2))
  exact Or.inr dv

#print axioms ald_sorted
#print axioms ald_member
#print axioms ald_factor
#print axioms ald_split

end FiveSeedForest
