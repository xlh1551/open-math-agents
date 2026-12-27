import CastaneaLift

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

-- Shift divisors and successor chains adapted from FiveNoFiveLevels1
-- and FiveNoFiveStops1. Base 17 still requires a separate level at 4.
theorem cst_17 (D : Data n S) (sm : 17 ∈ S) (h8 : 8 ∣ n.factorization 17) :
    256 ∣ n.factorization 17 := by
  have first := crd_cover D sm
  have h16 : 16 ∣ n.factorization 17 := cst_lift h8 (by decide : 18913 ∣ 17^8+1)
    (cst_square D first (by norm_num : Nat.Prime 18913) (by decide) (by decide))
  have h32 : 32 ∣ n.factorization 17 := cst_lift h16 (by decide : 257 ∣ 17^16+1)
    (cne_avoid D first (by decide) (by decide))
  have h64 : 64 ∣ n.factorization 17 := cst_lift h32 (by decide : 1409 ∣ 17^32+1)
    (cne_avoid D first (by decide) (by decide))
  have h128 : 128 ∣ n.factorization 17 := cst_lift h64 (by decide : 769 ∣ 17^64+1) (cst_769 D first)
  exact cst_lift h128 (by decide : 3329 ∣ 17^128+1)
    (cne_avoid D first (by decide) (by decide))

theorem cst_19 (D : Data n S) (sm : 19 ∈ S) :
    256 ∣ n.factorization 19 := by
  have first := crd_cover D sm
  have h2 := cst_even D sm
  have h4 : 4 ∣ n.factorization 19 := cst_lift h2 (by decide : 181 ∣ 19^2+1)
    (cst_fork D first (by norm_num : Nat.Prime 181) (by decide) (by norm_num : Nat.Prime 13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h8 : 8 ∣ n.factorization 19 := cst_lift h4 (by decide : 3833 ∣ 19^4+1)
    (cne_avoid D first (by decide) (by decide))
  have h16 : 16 ∣ n.factorization 19 := by
    apply cst_lift h8 (by decide : 15073 ∣ 19^8+1)
    intro hit
    obtain ⟨p0, x0⟩ := cne_jump D first (by norm_num : Nat.Prime 15073) (by decide)
      hit
    obtain ⟨p1, x1⟩ := cne_jump D p0 (by norm_num : Nat.Prime 7537) (by decide)
      (by rw [x0]; decide)
    obtain ⟨p2, x2⟩ := cne_jump D p1 (by norm_num : Nat.Prime 3769) (by decide)
      (by rw [x1]; decide)
    exact cne_avoid D p2 (v:=5) (by decide) (by decide) (by rw [x2]; decide)
  have h32 : 32 ∣ n.factorization 19 := cst_lift h16 (by decide : 97 ∣ 19^16+1)
    (cst_square D first (by norm_num : Nat.Prime 97) (by decide) (by decide))
  have h64 : 64 ∣ n.factorization 19 := by
    apply cst_lift h32 (by decide : 151681 ∣ 19^32+1)
    intro hit
    obtain ⟨p0, x0⟩ := cne_jump D first (by norm_num : Nat.Prime 151681) (by decide)
      hit
    exact cne_avoid D p0 (v:=149) (by decide) (by decide) (by rw [x0]; decide)
  have h128 : 128 ∣ n.factorization 19 := by
    apply cst_lift h64 (by decide : 36097 ∣ 19^64+1)
    intro hit
    obtain ⟨p0, x0⟩ := cne_jump D first (by norm_num : Nat.Prime 36097) (by decide)
      hit
    obtain ⟨p1, x1⟩ := cne_jump D p0 (by norm_num : Nat.Prime 18049) (by decide)
      (by rw [x0]; decide)
    exact cne_avoid D p1 (v:=5) (by decide) (by decide) (by rw [x1]; decide)
  exact cst_lift h128 (by decide : 257 ∣ 19^128+1)
    (cne_avoid D first (by decide) (by decide))

theorem cst_79 (D : Data n S) (sm : 79 ∈ S) :
    256 ∣ n.factorization 79 := by
  have first := crd_cover D sm
  have h2 := cst_even D sm
  have h4 : 4 ∣ n.factorization 79 := cst_lift h2 (by decide : 3121 ∣ 79^2+1)
    (cst_fork D first (by norm_num : Nat.Prime 3121) (by decide) (by norm_num : Nat.Prime 223)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h8 : 8 ∣ n.factorization 79 := cst_lift h4 (by decide : 1097 ∣ 79^4+1)
    (cne_avoid D first (by decide) (by decide))
  have h16 : 16 ∣ n.factorization 79 := cst_lift h8 (by decide : 97 ∣ 79^8+1)
    (cst_square D first (by norm_num : Nat.Prime 97) (by decide) (by decide))
  have h32 : 32 ∣ n.factorization 79 := cst_lift h16 (by decide : 1021793 ∣ 79^16+1)
    (cne_avoid D first (by decide) (by decide))
  have h64 : 64 ∣ n.factorization 79 := cst_lift h32 (by decide : 449 ∣ 79^32+1)
    (cne_avoid D first (by decide) (by decide))
  have h128 : 128 ∣ n.factorization 79 := cst_lift h64 (by decide : 257 ∣ 79^64+1)
    (cne_avoid D first (by decide) (by decide))
  exact cst_lift h128 (by decide : 769 ∣ 79^128+1) (cst_769 D first)

#print axioms cst_17
#print axioms cst_19
#print axioms cst_79

end FiveSeedForest
