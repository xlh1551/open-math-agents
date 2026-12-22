import HibiscusDistinct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_mod {K L P Q W : ℕ} (lp : 0<L) (wp : 0<W)
    (cube : W+3*P*L^2+K^4*Q=3*L+P^2*L^3)
    (ne : W≠3*L) (pd : B∣P) (qd : B∣Q) :
    B<W ∨ B<3*L := by
  have p0 : P ≡ 0 [MOD B] := Nat.modEq_zero_iff_dvd.mpr pd
  have q0 : Q ≡ 0 [MOD B] := Nat.modEq_zero_iff_dvd.mpr qd
  have left := (((p0.mul_left 3).mul_right (L^2)).add_left W).add (q0.mul_left (K^4))
  have right := ((p0.pow 2).mul_right (L^3)).add_left (3*L)
  rw [cube] at left
  have he : W ≡ 3*L [MOD B] := by simpa using left.symm.trans right
  by_contra! bad
  have hey := he.add_right (B-1)
  have h : W-1 ≡ 3*L-1 [MOD B] := by
    rw [show W+(B-1)=W-1+B by omega,show 3*L+(B-1)=3*L-1+B by omega] at hey
    exact Nat.ModEq.add_right_cancel' B hey
  change (W-1)%B=(3*L-1)%B at h
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
  omega

#print axioms hibiscus_mod

end FiveSeedForest
