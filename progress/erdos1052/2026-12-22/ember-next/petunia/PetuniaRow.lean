import PetuniaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pet_row (kp : 2≤k) (kt : k<t) (odd : Odd t) (eight : A%8=7)
    (nz : Odd z ∨ k+1=t) (safe : t≠3 ∨ ¬Odd z) (h : C=0 ∨ C=petC k) :
    let B := A*(2^k*z^2+2^(t-k)*A^2)
    B%16∈oxalBases C ∧ (B%16=14 ∨ A*z%2=1) := by
  dsimp only
  obtain ⟨mid,last⟩ := pet_index h
  have ot := Nat.odd_iff.mp odd
  by_cases top : k+1=t
  · have val := pet_top kp top odd eight safe
    refine ⟨?_,Or.inl val⟩
    rw [val,oxalBases,if_neg (by intro eq;have := mid eq;omega),
      if_neg (by intro eq;have := last eq;omega)]
    decide
  refine ⟨?_,Or.inr (Nat.odd_iff.mp
    ((Nat.odd_iff.mpr (by omega : A%2=1)).mul (nz.resolve_right top)))⟩
  rw [oxalBases]
  split
  · rename_i eq
    exact pet_middle kp (by omega) odd (mid eq) eight
  have dv : 4∣A*(2^k*z^2+2^(t-k)*A^2) := dvd_mul_of_dvd_right (Nat.dvd_add
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 kp) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2≤t-k by omega)) _)) _
  split <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> omega

theorem pet_vanish (R : ℕ) (tp : 3≤t) (safe : t≠3 ∨ ¬Odd z)
    (eq : c=2^t*A^2) :
    16∣z*c ∧ 16∣2*R*c := by
  have div : 8∣c := by rw [eq];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 tp) _
  refine ⟨?_,mul_dvd_mul (dvd_mul_right 2 R) div⟩
  rcases safe with high|even
  · rw [eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 4≤t)) _) _
  rw [Nat.odd_iff] at even
  exact mul_dvd_mul (by omega : 2∣z) div

#print axioms pet_row
#print axioms pet_vanish

end FiveSeedForest
