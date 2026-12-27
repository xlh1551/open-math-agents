import ArnicaDisjoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n a b c : ℕ} {S : Finset ℕ}

def arnU (c : ℕ) := (2^c+1)/3

noncomputable def arnForest (n : ℕ) (S : Finset ℕ) (c : ℕ) :=
  forest (ordinary n S) (arnU c)

noncomputable def arnCost (n : ℕ) (S : Finset ℕ) (c : ℕ) :=
  oddCost S (arnForest n S c)

structure ArnSeed (n : ℕ) (S : Finset ℕ) (c : ℕ) : Prop where
  base : AphSeed n S c
  odd : Odd c
  cap : arnU c*shiftProduct (arnForest n S c)∣2*n

theorem arn_identity (odd : Odd c) : 2^c+1=3*arnU c := by
  have hit : 3∣2^c+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  exact (Nat.mul_div_cancel' hit).symm

theorem arn_factor (odd : Odd c) : arnU c∣2^c+1 := by
  rw [arn_identity odd]
  exact dvd_mul_left _ _

theorem arn_div (odd : Odd c) (div : b∣c) : arnU b∣arnU c := by
  have h := aty_lift odd div
  rw [arn_identity (odd.of_dvd_nat div),arn_identity odd] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h

theorem arn_restrict (seed : ArnSeed n S c) (div : b∣c) : ArnSeed n S b :=
  ⟨aph_restrict seed.base seed.odd div,seed.odd.of_dvd_nat div,arn_cap seed.cap (arn_div seed.odd div)⟩

theorem arn_start (D : Data n S) : ArnSeed n S (padicValNat 2 n) := by
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := D.residue;omega)
  exact ⟨aph_initial D,odd,seed_shiftProduct_dvd D (arn_factor odd) (filter_subset _ _)⟩

theorem arn_initial_bound (D : Data n S) :
    arnCost n S (padicValNat 2 n)≤oddCost S (sourceForest n S 2) := by
  unfold arnCost arnForest sourceForest
  rw [canopy_seed]
  exact arn_cost_mono S (arn_mono _ (arn_factor (arn_start D).odd))

theorem arn_clean (seed : ArnSeed n S c) : ∀ s∈insert 2 S,¬s∣arnU c := by
  intro s m dv
  have hit := dv.trans (arn_factor seed.odd)
  rcases mem_insert.mp m with rfl|sm
  · have := Nat.odd_iff.mp seed.odd
    have power := dvd_pow_self 2 (show c≠0 by omega)
    omega
  exact seed.base.clean s sm hit

theorem arn_squarefree (D : Data n S) (seed : ArnSeed n S c) :
    Squarefree (arnU c) ∧ ¬3∣arnU c := by
  have sq := aph_squarefree D seed.base (by have := Nat.odd_iff.mp seed.odd;omega)
  refine ⟨sq.squarefree_of_dvd (arn_factor seed.odd),?_⟩
  intro hit
  apply Nat.squarefree_iff_prime_squarefree.mp sq 3 Nat.prime_three
  rw [arn_identity seed.odd]
  exact Nat.mul_dvd_mul_left 3 hit

#print axioms arn_identity
#print axioms arn_factor
#print axioms arn_div
#print axioms arn_restrict
#print axioms arn_start
#print axioms arn_initial_bound
#print axioms arn_clean
#print axioms arn_squarefree

end FiveSeedForest
