import ZelkovaLine

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zelk_divide (line : zelkDet i j l x y z = 0) :
    z ∣ x*y*((j:ℤ)-i).natAbs := by
  have eq : ((x:ℤ)*y)*(j-i:ℤ) =
      (z:ℤ)*((j-l:ℤ)*y+(l-i:ℤ)*x) := by
    unfold zelkDet at line
    linear_combination line
  have dvd : (z:ℤ) ∣ ((x:ℤ)*y)*(j-i:ℤ) := ⟨_,eq⟩
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dvd

theorem zelk_anchor (one : ZelkPoint E D A w s r b u i x)
    (two : ZelkPoint E D A w s r b u j y) (ne : i ≠ j) :
    0 < x*y*((j:ℤ)-i).natAbs ∧ x*y*((j:ℤ)-i).natAbs < 2^(w+2*A+2) := by
  obtain ⟨_,_,R₀,_⟩ := one.data
  obtain ⟨_,_,R₁,_⟩ := two.data
  have dx := R₀.mod4
  have dy := R₁.mod4
  have pos : 0 < ((j:ℤ)-i).natAbs := by omega
  have hi := one.bound
  have hj := two.bound
  have lim : ((j:ℤ)-i).natAbs < 2^w := by omega
  have xp : 0 < x := by omega
  have yp : 0 < y := by omega
  refine ⟨by positivity,?_⟩
  have hit := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt R₀.size R₁.size) lim
  rw [←pow_add,←pow_add] at hit
  exact hit.trans_le (Nat.pow_le_pow_right (by decide) (by have := R₀.short;omega))

#print axioms zelk_divide
#print axioms zelk_anchor

end FiveSeedForest
