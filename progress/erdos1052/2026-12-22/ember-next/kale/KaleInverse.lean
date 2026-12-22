import KaleCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kale_inverse {P X : ℤ}
    (dp : 0<d) (ok : Ivy (d-1))
    (main : 2^u*d^2+1 ≡ d*q [MOD 2^j])
    (vp : 39≤u) (sq : w+w=u+3) (sm : 256*q<2^u)
    (xv : X.natAbs=2^w) (pn : P≠0)
    (mu : m≤u) (mj : m+m≤j)
    (room : u+w+4*Nat.log 2 P.natAbs+9≤m+m)
    (inv : P*((q:ℤ)+X) ≡ 1 [ZMOD 2^m]) : False := by
  let T := P*((q:ℤ)+X)-1
  let B : ℤ := ((2^u:ℕ):ℤ)
  have mb : (2:ℤ)^m∣B := by unfold B;push_cast;exact pow_dvd_pow _ mu
  have mt : (2:ℤ)^m∣T := Int.modEq_iff_dvd.mp inv.symm
  have xabs : |X|=((2^w : ℕ):ℤ) := by rw [←xv,Int.natCast_natAbs]
  have xw : (2:ℤ)^w∣X := by
    rw [←dvd_abs,xabs]
    push_cast
    exact dvd_refl _
  have eq : X^2=8*B := by
    rw [←sq_abs,xabs]
    unfold B
    push_cast
    rw [pow_two,←pow_add,sq,pow_add,mul_comm]
    rfl
  have md : (1:ℤ)+B*d^2 ≡ (d:ℤ)*q [ZMOD 2^j] := by
    rw [add_comm]
    unfold B
    have h := Int.natCast_modEq_iff.mpr main
    push_cast at h ⊢
    exact h
  have actual := kale_actual (P:=P) (R:=1-P*X+T) md (by unfold T;ring)
  obtain ⟨one,two,three⟩ := kale_precise (by omega : w≤m) mj (by omega) xw mb mt eq actual
  exact kale_grid dp ok (Nat.pow_log_le_self 2 (by omega : P.natAbs≠0))
    (Nat.lt_pow_succ_log_self (by decide : 1<2) _) vp sq sm xv rfl mu room one two three

#print axioms kale_inverse

end FiveSeedForest
