import CrocusCancel

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}

structure CrocusCut (j l b : ℕ) (Q X Y H Δ : ℤ) : Prop where
  large : 2≤b
  below : b<j
  oq : Q%2=1
  ox : X%2=1
  oh : H%2=1
  main : 2^(l+2*b)*H^2+2^b*(X*H+Y)=2^j*Q
  disc : X^2=Δ+4*2^(l+b)*Y

theorem crocus_y_odd (cut : CrocusCut j l b Q X Y H Δ) : Y%2=1 := by
  have ev : (2:ℤ)^(b+1) ∣ 2^b*(X*H+Y) := by
    rw [eq_sub_of_add_eq' cut.main]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ cut.below) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by have := cut.large;omega)) _)
  obtain ⟨c,hc⟩ := ev
  rw [pow_succ,mul_assoc] at hc
  have := mul_left_cancel₀ (by positivity : (2:ℤ)^b≠0) hc
  have : X*H%2=1 := by rw [Int.mul_emod,cut.ox,cut.oh];decide
  omega

theorem crocus_split (cut : CrocusCut j l b Q X Y H Δ) (wide : l+2*b<j) :
    ∃ Z : ℤ, CrocusDet (l+b) (j-(l+2*b)) Q X Y H Z Δ := by
  let w := j-(l+2*b)
  let Z := Q*2^w-H^2
  have lin : X*H+Y=2^(l+b)*Z := by
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^b≠0)
    rw [←mul_assoc,←pow_add,show b+(l+b)=l+2*b by omega]
    have main := cut.main
    rw [show (2:ℤ)^j=2^(l+2*b)*2^w by rw [←pow_add];unfold w;congr 1;omega] at main
    unfold Z
    linear_combination main
  have om : H^2%2=1 := by rw [sq,Int.mul_emod,cut.oh];decide
  have ev := dvd_mul_of_dvd_right (dvd_pow_self (2:ℤ) (by unfold w;omega : w≠0)) Q
  have od : Δ%2=1 := by
    have eq := cut.disc
    have : X^2%2=1 := by rw [sq,Int.mul_emod,cut.ox];decide
    rw [mul_assoc (4:ℤ)] at eq
    omega
  exact ⟨Z,by have := cut.large;omega,by omega,cut.oq,by unfold Z;omega,
    crocus_y_odd cut,od,by change Q*2^w=Z+H^2;unfold Z;ring,lin,cut.disc⟩

#print axioms crocus_y_odd
#print axioms crocus_split

end FiveSeedForest
