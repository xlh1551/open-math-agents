import JadePair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jade_one (res : e%8=1) : 2^(e/2) ≡ 1 [MOD 15] := by
  rw [show e/2=4*(e/8) by omega,pow_mul]
  simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 15] by decide).pow (e/8)

theorem jade_five (res : e%8=5) : 2^(e/2)+1 ≡ 0 [MOD 5] := by
  rw [show e/2=4*(e/8)+2 by omega,pow_add,pow_mul]
  have md := (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (e/8)
  rw [one_pow] at md
  exact ((md.mul_right (2^2)).add_right 1).trans (by decide)

theorem jade_three (res : e%4=3) : 2^(e/2)+1 ≡ 0 [MOD 3] := by
  rw [show e/2=2*(e/4)+1 by omega,pow_add,pow_mul]
  have md := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (e/4)
  rw [one_pow] at md
  exact ((md.mul_right (2^1)).add_right 1).trans (by decide)

theorem jade_eight (odd : Odd e) (md : e*k%8=2) :
    (e%4=1 → k%8=2) ∧ (e%4=3 → k%8=6) := by
  have := Nat.odd_iff.mp odd
  rw [Nat.mul_mod] at md
  rcases (show e%8=1 ∨ e%8=3 ∨ e%8=5 ∨ e%8=7 by omega) with h|h|h|h <;>
    rw [h] at md <;> omega

theorem jade_cancel (ep : e.Prime) (lt : L<e) (lp : 0<L) (dv : L∣e*k) : L∣k := by
  have cop := ep.coprime_iff_not_dvd.mpr (show ¬e∣L from fun d => lt.not_ge (Nat.le_of_dvd lp d))
  exact cop.symm.dvd_of_dvd_mul_left dv

theorem jade_difference (le : x<y) (hit : x ≡ y [MOD e]) :
    ∃k,0<k ∧ x+e*k=y := by
  obtain ⟨k,eq⟩ := (Nat.modEq_iff_dvd' le.le).mp hit
  refine ⟨k,?_,by omega⟩
  by_contra! no
  rw [show k=0 by omega,mul_zero] at eq
  omega

#print axioms jade_one
#print axioms jade_five
#print axioms jade_three
#print axioms jade_eight
#print axioms jade_cancel
#print axioms jade_difference

end FiveSeedForest
