import CrocusBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}
variable {q : ℤ}

theorem crocus_normalize (base : CrocusBase j l c L D q C)
    (odd : W%2=1) (oh : H%2=1) (big : 2≤b) (lt : b<j)
    (eq : W*D=2^b*H+T) :
    ∃ Y : ℤ, 2^b*Y=2^l*T^2+W*q*T+W^2*C ∧
      CrocusCut j l b (W^2*q) (2*2^l*T+W*q) Y H (W^2*(q^2-4*(2^l*C))) := by
  have key : 2^l*(2^b*H+T)^2+W*q*(2^b*H+T)+W^2*C=2^j*(W^2*q) := by
    rw [←eq]
    linear_combination W^2*base.main
  have exp : 2^(l+2*b)*H^2+2^b*((2*2^l*T+W*q)*H)+
      (2^l*T^2+W*q*T+W^2*C)=2^j*(W^2*q) := by
    rw [pow_add,mul_comm 2 b,pow_mul]
    linear_combination key
  have dv : (2:ℤ)^b ∣ 2^l*T^2+W*q*T+W^2*C := by
    rw [eq_sub_of_add_eq' exp]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ lt.le) _)
      (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) (dvd_mul_right _ _))
  obtain ⟨Y,hY⟩ := dv
  have oq : W^2*q%2=1 := by
    rw [sq,Int.mul_emod,Int.mul_emod W,odd,base.oq]
    decide
  have ox : (2*2^l*T+W*q)%2=1 := by
    have : W*q%2=1 := by rw [Int.mul_emod,odd,base.oq];decide
    rw [mul_assoc]
    omega
  refine ⟨Y,hY.symm,big,lt,oq,ox,oh,?_,?_⟩
  · rw [mul_add (2^b:ℤ),←hY,←add_assoc]
    exact exp
  · rw [pow_add]
    linear_combination (4*2^l)*hY

#print axioms crocus_normalize

end FiveSeedForest
