import DelphiniumTwo

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem delphinium_run (iy : Ivy Y) (kp : 1≤k)
    (md : Y/2^v+2 ≡ 2^k [MOD 2^(k+1)]) : (k-1)%4=0 := by
  have sm : 2^k<2^(k+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have rm : (Y/2^v+2)%2^(k+1)=2^k :=
    (show (Y/2^v+2)%2^(k+1)=2^k%2^(k+1) from md).trans (Nat.mod_eq_of_lt sm)
  have eq := Nat.mod_add_div (Y/2^v+2) (2^(k+1))
  rw [rm] at eq
  generalize (Y/2^v+2)/2^(k+1)=a at eq
  apply lantana_run iy (i:=v) (y:=a)
  rw [Nat.sub_add_cancel kp]
  rw [pow_succ] at eq
  nlinarith only [eq]

theorem delphinium_complement (high : 2^w∣Y+1+2^v*t) (vw : v≤w) :
    2^(w-v)∣Y/2^v+1+t := by
  have d := (pow_dvd_pow 2 vw).trans high
  obtain ⟨a,eq⟩ := (Nat.dvd_add_left (dvd_mul_right (2^v) t)).mp d
  have cut := yam_divide (by positivity : 0<2^v) eq
  rw [eq,←mul_add] at high
  rw [cut]
  apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^v)
  rw [←pow_add,Nat.add_sub_of_le vw]
  exact high

theorem delphinium_minus (co : s%2=1) (dv : 2^(k+1)∣x+2^k*s) :
    x ≡ 2^k [MOD 2^(k+1)] := by
  apply (borage_low co).add_right_cancel
  rw [←mul_two (2^k),←pow_succ]
  exact dv.modEq_zero_nat.trans (dvd_refl _).zero_modEq_nat

#print axioms delphinium_run
#print axioms delphinium_complement
#print axioms delphinium_minus

end FiveSeedForest
