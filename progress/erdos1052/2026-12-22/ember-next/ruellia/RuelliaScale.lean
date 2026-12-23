import RuelliaSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def rllBit (C : ℕ) := if C%15=0 then 0 else 1

theorem rll_floor (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (start : 2≤l) (step : l+(a+2)=k)
    (deep : k≤m) :
    2^(a+1)*(2*pavC d l+rllBit (pavC d l))≤pavC d k ∧
    pavC d k<2^(a+2)*(pavC d l+1) := by
  have hi := (qis_block bad H (step.le.trans deep)).2
  rw [step] at hi
  refine ⟨?_,hi⟩
  have nx := show l+1≤m by omega
  obtain ⟨b,_,eq⟩ := pav_child bad H nx
  have cap : 2*pavC d l+rllBit (pavC d l)≤pavC d (l+1) := by
    unfold rllBit
    split
    · omega
    by_cases bz : b=0
    · have ev := pav_double (pav_digit bad H start (by omega))
        (pav_digit bad H (by omega) nx) (by omega)
      omega
    omega
  have lo := (qis_block bad H (show l+1+(a+1)≤m by omega)).1
  rw [show l+1+(a+1)=k by omega] at lo
  exact (Nat.mul_le_mul_left _ cap).trans lo

theorem rll_scale (sz : k=2*a+2+i) (lo : 2^(a+1)*(2*C+b)≤c)
    (hi : c<2^(a+2)*(C+1)) (sm : (c+1)^2<2^(k+2)*(s+2))
    (lg : 2^(k+2)*s<c^2) (fin : k=m → 2^(k+2)*(s+1)≤c^2) :
    (2*C+b)^2<4*2^i*(s+2) ∧ 2^i*s<(C+1)^2 ∧
    (k=m → 2^i*(s+1)<(C+1)^2) := by
  have upper := Nat.pow_lt_pow_left hi (by decide : 2≠0)
  rw [mul_pow] at upper
  have w : (2:ℕ)^(k+2)=(2^(a+2))^2*2^i := by
    rw [←pow_mul,←pow_add,show k+2=(a+2)*2+i by omega]
  have v : (2:ℕ)^(k+2)=(2^(a+1))^2*(4*2^i) := by
    rw [←pow_mul,show (4:ℕ)=2^2 by decide,←pow_add,←pow_add,
      show k+2=(a+1)*2+(2+i) by omega]
  rw [w,mul_assoc] at lg
  refine ⟨?_,Nat.lt_of_mul_lt_mul_left (lg.trans upper),?_⟩
  · have mlt := (Nat.pow_le_pow_left (lo.trans (Nat.le_succ c)) 2).trans_lt sm
    rw [mul_pow,v,mul_assoc ((2^(a+1))^2)] at mlt
    exact Nat.lt_of_mul_lt_mul_left mlt
  intro km
  have z := fin km
  rw [w,mul_assoc] at z
  exact Nat.lt_of_mul_lt_mul_left (z.trans_lt upper)

#print axioms rll_floor
#print axioms rll_scale

end FiveSeedForest
