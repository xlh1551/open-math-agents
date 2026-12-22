import QuercusIvy

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem quercus_fourth (lp : 0<l) (rp : 16≤R) (ar : 2*a≤R)
    (one : l^2≤128*R) (two : C^2≤256*R^2*l) (size : s≤l*(34*a+2*C)) :
    s^4<2^44*R^7 := by
  have t : (34*a+2*C)^2≤2700*R^2*l := by
    have sl := Nat.le_mul_of_pos_right (R^2) lp
    have au := (Nat.pow_le_pow_left ar 2).trans sl
    have cross : 2*(34*a)*(2*C)≤(34*a)^2+(2*C)^2 := by
      nlinarith [sq_nonneg ((34:ℤ)*a-2*C)]
    nlinarith only [au,two,cross,Nat.zero_le (R^2*l)]
  have sq : s^2≤2700*R^2*l^3 := by
    apply (Nat.pow_le_pow_left size 2).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ t).trans
    exact le_of_eq (by ring)
  calc
    s^4 = (s^2)^2 := by ring
    _ ≤ (2700*R^2*l^3)^2 := Nat.pow_le_pow_left sq _
    _ = 2700^2*R^4*(l^2)^3 := by ring
    _ ≤ 2700^2*R^4*(128*R)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left one _)
    _ = (2700^2*128^3)*R^7 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

theorem quercus_power (rp : 16≤R) (time : a=Nat.log 2 R+1)
    (rate : Quercus ivyWords a s) : s^4<2^44*R^7 := by
  obtain ⟨l,m,lp,low,high,size⟩ := rate
  obtain ⟨ap,_,cap,ar⟩ := quercus_length rp time
  obtain ⟨one,two⟩ := quercus_counts lp ap cap low high
  exact quercus_fourth lp rp ar one two size

#print axioms quercus_fourth
#print axioms quercus_power

end FiveSeedForest
