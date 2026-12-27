import CardinalSplit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n A B d : ℕ} {S : Finset ℕ}

theorem crd_seed (D : Data n S) :
    let T := sourceForest n S 2
    (2^padicValNat 2 n+1)*shiftProduct T =
      (2^charge T 2 * aubOdd S T)*(∏ r ∈ T, r) := by
  intro T
  have clean : ∀ s ∈ insert 2 S, ¬s ∣ 2^padicValNat 2 n+1 := by
    intro s m
    rcases mem_insert.mp m with rfl|sm
    · have := dvd_pow_self 2 (arn_start D).odd.pos.ne'
      omega
    exact repeated_avoids_seed D sm
  have sub : forest (ordinary n S) (2^padicValNat 2 n+1) ⊆ ordinary n S :=
    filter_subset _ _
  have eq := arn_balance D (Nat.succ_pos _) clean
    (seed_shiftProduct_dvd D (dvd_refl _) sub)
  have no : 2 ∉ S := fun m => ((D.repeated 2).mp m).2.1 rfl
  have first : (2^padicValNat 2 n+1)*shiftProduct T =
      (∏ s ∈ insert 2 S, s^charge T s)*(∏ r ∈ T, r) := by
    unfold T sourceForest
    rw [canopy_seed]
    exact eq
  rw [prod_insert no] at first
  exact first

theorem crd_balance (D : Data n S) :
    let T := sourceForest n S 2
    let O := crdOutside n S
    2^charge T 2 * (aubOdd S T * (∏ p ∈ O, (crdPower n p+1))) =
      2^(padicValNat 2 n+1) * ∏ p ∈ O, crdPower n p := by
  intro T O
  have sub : T ⊆ ordinary n S := filter_subset _ _
  have pos : 0 < ∏ r ∈ T, r :=
    prod_pos fun _ m => (Nat.prime_of_mem_primeFactors (mem_filter.mp (sub m)).1).pos
  obtain ⟨left, right⟩ := crd_split D
  rw [crd_seed D] at right
  apply Nat.eq_of_mul_eq_mul_right pos
  calc
    _ = (∏ p ∈ O, (crdPower n p+1)) *
        ((2^charge T 2 * aubOdd S T)*(∏ r ∈ T, r)) := by ring
    _ = 2*n := right
    _ = 2*((∏ p ∈ O, crdPower n p)*(2^padicValNat 2 n*(∏ r ∈ T, r))) :=
      congrArg (2*·) left.symm
    _ = _ := by rw [pow_succ]; ring

theorem crd_head (D : Data n S) :
    let T := sourceForest n S 2
    2^padicValNat 2 n < 2^charge T 2 * aubOdd S T := by
  intro T
  have sub : T ⊆ ordinary n S := filter_subset _ _
  have pos : 0 < ∏ r ∈ T, r :=
    prod_pos fun _ m => (Nat.prime_of_mem_primeFactors (mem_filter.mp (sub m)).1).pos
  have le : (∏ r ∈ T, r) ≤ shiftProduct T :=
    prod_le_prod' (fun _ _ => Nat.le_succ _)
  change 2^padicValNat 2 n+1 ≤ 2^charge T 2 * aubOdd S T
  apply Nat.le_of_mul_le_mul_right _ pos
  exact (Nat.mul_le_mul_left _ le).trans_eq (crd_seed D)

#print axioms crd_seed
#print axioms crd_balance
#print axioms crd_head

end FiveSeedForest
