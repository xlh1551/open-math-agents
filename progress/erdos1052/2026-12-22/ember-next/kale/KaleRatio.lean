import KaleRecord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P X c : ℤ}

theorem kale_ratio {s : ℕ} (w : (q:ℤ)+X+e*k=3+((2^u:ℕ):ℤ))
    (su : s≤u) (res : (A:ℤ)*e ≡ c [ZMOD 2^s]) :
    (A:ℤ)*(q+X) ≡ 3*(A:ℤ)-c*k [ZMOD 2^s] := by
  have big : (2:ℤ)^s ∣ ((2^u:ℕ):ℤ) := by push_cast;exact pow_dvd_pow 2 su
  have mo : (q:ℤ)+X+e*k ≡ 3 [ZMOD 2^s] := w.symm ▸ Int.add_modEq_left_iff.mpr big
  have eq := (mo.mul_left A).sub (res.mul_right k)
  convert eq using 1 <;> ring

theorem kale_cancel {Z : ℤ} (odd : A%2=1) (eq : P*Z=A)
    (md : (A:ℤ)*X ≡ Z [ZMOD 2^s]) : P*X ≡ 1 [ZMOD 2^s] := by
  have cop : IsCoprime (2:ℤ) (A:ℤ) := by
    refine ⟨-((A/2:ℕ):ℤ),1,?_⟩
    omega
  apply Int.modEq_iff_dvd.mpr
  apply cop.pow_left.dvd_of_dvd_mul_right
  have t := Int.modEq_iff_dvd.mp (md.mul_left P)
  rw [eq] at t
  rw [show (1-P*X)*A=(A:ℤ)-P*(A*X) by ring]
  exact t

theorem kale_divisor (H : GingerRecord e d j h u g m q k) (odd : A%2=1)
    (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)])
    (dv : 3*(A:ℤ)-c*k∣(A:ℤ)) :
    4*Nat.log 2 e<3*u+8*Nat.log 2 A+21 := by
  obtain ⟨_,_,X,hx,w⟩ := kale_ginger H
  obtain ⟨P,hp⟩ := dv
  have same : P*(3*(A:ℤ)-c*k)=A := by rw [mul_comm];exact hp.symm
  have pn : P≠0 := by intro hz;rw [hz,zero_mul] at same;omega
  have cap : P.natAbs≤A := by
    have div : P∣(A:ℤ) := ⟨_,same.symm⟩
    have t := Int.natAbs_dvd_natAbs.mpr div
    rw [Int.natAbs_natCast] at t
    exact Nat.le_of_dvd (by omega) t
  have md := kale_ratio w (by have := H.dist;omega : Nat.log 2 e≤u) res
  have high := kale_unit H hx pn (kale_cancel odd same md)
  have := Nat.log_mono_right (b:=2) cap
  omega

#print axioms kale_ratio
#print axioms kale_cancel
#print axioms kale_divisor

end FiveSeedForest
