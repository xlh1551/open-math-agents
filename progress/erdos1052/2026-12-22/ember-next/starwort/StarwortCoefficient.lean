import StarwortTime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem starwort_sign (md : (q:ℤ) ≡ δ [ZMOD 2^w]) :
    ∃ P α : ℤ, Odd P ∧ P.natAbs=1 ∧ P*q=(δ.natAbs:ℤ)+α*2^w := by
  have ex : ∃ P : ℤ, Odd P ∧ P.natAbs=1 ∧ P*δ=δ.natAbs := by
    by_cases pos : 0≤δ
    · exact ⟨1,by decide,rfl,by rw [one_mul];omega⟩
    exact ⟨-1,by decide,rfl,by rw [neg_one_mul];omega⟩
  obtain ⟨P,op,pu,eq⟩ := ex
  have link := (md.mul_left P).symm
  rw [eq] at link
  obtain ⟨α,ha⟩ := Int.modEq_iff_add_fac.mp link
  exact ⟨P,α,op,pu,by rw [ha];ring⟩

theorem starwort_coefficient (pu : P.natAbs=1) (eq : P*q=(Q:ℤ)+α*2^w)
    (upper : q<2^m) (size : Q<2^(a-2)) (ap : 5≤a) (hp : 2≤H)
    (ms : 2*m=2*w+t+g) (high : H=2*(g+t+1)) :
    α.natAbs≤2^(a*H-1) := by
  have pay := Int.natAbs_sub_le (P*q) (Q:ℤ)
  rw [show P*q-(Q:ℤ)=α*2^w by rw [eq];ring,Int.natAbs_mul,Int.natAbs_pow,
    show (2:ℤ).natAbs=2 by decide,Int.natAbs_mul,pu,one_mul,Int.natAbs_natCast,Int.natAbs_natCast] at pay
  have le : a+H≤a*H := by nlinarith
  have left := Nat.pow_le_pow_right (by decide : 0<2) (show m≤a*H-2+w by omega)
  have right := Nat.pow_le_pow_right (by decide : 0<2) (show a-2≤a*H-2+w by omega)
  apply le_of_mul_le_mul_right _ (by positivity : 0<2^w)
  rw [←pow_add,show a*H-1+w=a*H-2+w+1 by omega,pow_succ]
  omega

#print axioms starwort_sign
#print axioms starwort_coefficient

end FiveSeedForest
