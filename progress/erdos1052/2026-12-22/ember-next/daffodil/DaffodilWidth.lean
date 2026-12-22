import CrocusResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem daffodil_width (big : 3≤h) (least : 2^h≤x+1)
    (cap : d<2^j) (small : T<2^b) (id : d+T=2^b*x) :
    b≤j-h := by
  have pw : 2^h=2^(h-1)*2 := by rw [←pow_succ,show h-1+1=h by omega]
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤h-1 by omega)
  have mul := Nat.mul_le_mul_left (2^b) (show 2^(h-1)+1≤x by omega)
  rw [mul_add,mul_one,←pow_add] at mul
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (by omega : 2^(b+(h-1))<2^j)
  omega

theorem daffodil_cost (bad : PoppyBad e d)
    (pos : 0<v) (stop : a+v≤bayWidth d-bayHeight d)
    (small : T<2^(a+1)) (id : d+T=2^(a+v)*x) :
    5*v≤bayWidth d-bayHeight d+6*(elmDistance e (2*bayWidth d)+Nat.log 2 e)+43 ∧
    125*v<7*e+125 := by
  have hi : d<2^bayWidth d := Nat.lt_pow_succ_log_self (by decide) _
  have width : a+1+(v-1)=a+v := by omega
  have dv : (2:ℤ)^(a+1+(v-1)) ∣ 1*((2^bayWidth d-d:ℕ):ℤ)-T := by
    rw [width,one_mul,Nat.cast_sub hi.le,sub_sub,←Nat.cast_add,id]
    push_cast
    exact dvd_sub (pow_dvd_pow _ (by omega)) (dvd_mul_right _ _)
  have tiny : |(T:ℤ)|≤2^(a+1+0) := by
    rw [abs_of_nonneg (by positivity),add_zero]
    exact_mod_cast small.le
  obtain ⟨lo,up⟩ := crocus_failure (W := (1:ℤ)) bad (by decide) (by decide) (by decide) tiny (by omega) dv
  omega

#print axioms daffodil_width
#print axioms daffodil_cost

end FiveSeedForest
