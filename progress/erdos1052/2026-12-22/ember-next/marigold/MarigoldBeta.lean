import MarigoldAlpha

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X Y α β c : ℤ}

theorem marigold_beta (pr : P.natAbs≤R) (qr : Q≤R) (rp : 16≤R)
    (time : w=s/2) (sc : u=t+2*w) (vu : v≤u) (xv : X.natAbs=2^v)
    (low : q≤2^u) (tiny : 2^t≤4*R)
    (inv : P*(q+X) ≡ Q [ZMOD 2^s]) :
    ∃ β : ℤ, β*(2^w)^2=P*(q+X)-Q ∧ (β*Q).natAbs≤R^4 := by
  have pv : ((2:ℤ)^w)^2∣2^s := by rw [←pow_mul];exact pow_dvd_pow _ (by omega)
  obtain ⟨β,id⟩ := pv.trans (Int.modEq_iff_dvd.mp inv.symm)
  refine ⟨β,by rw [mul_comm];exact id.symm,?_⟩
  have cap := Int.natAbs_sub_le (P*(q+X)) (Q:ℤ)
  rw [id,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,
    Int.natAbs_pow,Int.natAbs_pow] at cap
  change (2^w)^2*β.natAbs≤P.natAbs*((q:ℤ)+X).natAbs+Q at cap
  have up := Int.natAbs_add_le (q:ℤ) X
  rw [Int.natAbs_natCast,xv] at up
  have vv := Nat.pow_le_pow_right (by decide : 0<2) vu
  have hu : 2^u≤4*R*(2^w)^2 := by
    rw [sc,pow_add,←pow_mul,mul_comm w]
    exact Nat.mul_le_mul_right _ tiny
  have sum : ((q:ℤ)+X).natAbs≤8*R*(2^w)^2 := by nlinarith only [up,vv,hu,low]
  have pos : 0<(2^w)^2 := by positivity
  have b3 : β.natAbs≤R^3 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have tail := Nat.le_mul_of_pos_right Q pos
    have high : R*(8*R)+Q≤R^3 := by
      have := Nat.le_self_pow (by decide : 2≠0) R
      nlinarith [Nat.mul_le_mul_left (R^2) rp]
    nlinarith only [cap,Nat.mul_le_mul pr sum,tail,Nat.mul_le_mul_right ((2^w)^2) high]
  rw [Int.natAbs_mul,Int.natAbs_natCast,pow_succ]
  exact Nat.mul_le_mul b3 qr

#print axioms marigold_beta

end FiveSeedForest
