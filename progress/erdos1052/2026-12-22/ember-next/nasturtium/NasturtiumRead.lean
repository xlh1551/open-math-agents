import NasturtiumLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nast_read (small : D<X) (dv : X^(i+1)∣x+1+(D+X*Y)) :
    x%X+1+D=X ∧ X^i∣x/X+1+Y := by
  have pos : 0<X := by omega
  have md : x%X+1+D ≡ 0 [MOD X] := by
    have low : x+1+(D+X*Y) ≡ 0 [MOD X] :=
      Nat.modEq_zero_iff_dvd.mpr ((dvd_pow_self _ (Nat.succ_ne_zero i)).trans dv)
    have one : X*Y ≡ 0 [MOD X] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have red : x%X ≡ x [MOD X] := by simp [Nat.ModEq]
    simpa only [add_zero] using ((red.add_right 1).add (one.symm.add_left D)).trans low
  have eq : x%X+1+D=X := by
    have lt := Nat.mod_lt x pos
    obtain ⟨k,hk⟩ := Nat.modEq_zero_iff_dvd.mp md
    rcases k with _|_|k
    · rw [mul_zero] at hk;omega
    · simpa using hk
    have := Nat.mul_le_mul_left X (show 2≤k+1+1 by omega)
    omega
  have id : x+1+(D+X*Y)=X*(x/X+1+Y) := by
    rw [mul_add,mul_add,mul_one]
    have := Nat.mod_add_div x X
    omega
  rw [id,pow_succ'] at dv
  exact ⟨eq,Nat.dvd_of_mul_dvd_mul_left pos dv⟩

theorem nast_split (small : A*D<X) (dv : X^(i+1)∣x+1+A*(D+X*Y)) :
    x%X+1+A*D=X ∧ X^i∣x/X+1+A*Y := by
  rw [mul_add,mul_left_comm A X] at dv
  exact nast_read small dv

#print axioms nast_read
#print axioms nast_split

end FiveSeedForest
