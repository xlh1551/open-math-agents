import LaurelSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem laurel_apart (ne : x≠y) (one : x^2≤y^2+E) (two : y^2≤x^2+E) : x≤E := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · have step := Nat.pow_le_pow_left (show x+1≤y from lt) 2
    nlinarith only [step,two,Nat.zero_le x]
  have step := Nat.mul_le_mul_left x (show y+1≤x from lt)
  have cut := Nat.mul_le_mul_right y lt.le
  nlinarith only [one,step,cut]

theorem laurel_compare (tp : 0<t) (one : x^2+A=B+C) (two : y^2+D=t^2*B+C)
    (low : A+C≤R) (high : D+C≤R) (ne : t*x≠y) : x≤2*t*R := by
  have ex := Nat.mul_le_mul_left (t^2) (show x^2≤B+R by omega)
  have ey := Nat.mul_le_mul_left (t^2) (show B≤x^2+R by omega)
  rw [mul_add,←mul_pow] at ex ey
  have wide : R≤t^2*R := Nat.le_mul_of_pos_left _ (by positivity)
  have small := laurel_apart (E:=2*(t^2*R)) ne (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ tp
  rw [show t*(2*t*R)=2*(t^2*R) by ring]
  exact small

theorem laurel_collision (size : 3≤M) (cap : q≤M) (sm1 : u<M) (sm2 : v<M)
    (low : 2^c≤x^2) (odd : Odd y) (apart : 2*k+6*M+2<c)
    (first : x^2+4*2^u=4*2^c*q+q^2)
    (second : y^2+4*2^v=4*2^(c+2*k)*q+q^2) : k=0 ∧ u=v := by
  have step : 4*2^(c+2*k)*q=(2^k)^2*(4*2^c*q) := by
    rw [pow_add,mul_comm 2 k,pow_mul];ring
  rw [step] at second
  have same : 2^k*x=y := by
    by_contra ne
    have one := laurel_error size cap sm1
    have two := laurel_error size cap sm2
    have bound := laurel_compare (by positivity : 0<2^k) first second
      (show 4*2^u+q^2≤2^(3*M) by omega) (by omega) ne
    have exp : 2*2^k*2^(3*M)=2^(k+3*M+1) := by rw [pow_succ',pow_add,mul_assoc]
    rw [exp] at bound
    have hit := low.trans (Nat.pow_le_pow_left bound 2)
    rw [←pow_mul] at hit
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hit
    omega
  have zero : k=0 := by
    by_contra pos
    have := dvd_mul_of_dvd_left (dvd_pow_self 2 pos) x
    rw [same] at this
    have := Nat.odd_iff.mp odd
    omega
  subst k
  simp only [pow_zero,one_mul,one_pow] at same second
  subst y
  have uv : 2^u=2^v := by omega
  exact ⟨rfl,le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp uv.le)
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp uv.ge)⟩

#print axioms laurel_apart
#print axioms laurel_compare
#print axioms laurel_collision

end FiveSeedForest
