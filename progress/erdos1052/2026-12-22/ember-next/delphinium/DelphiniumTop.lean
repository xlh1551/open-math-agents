import DelphiniumRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem delphinium_top (H : Delphinium D Y w u z) (val : z=1+2^v+2^L*s)
    (vp : 4≤v) (vl : v<L) (lw : 2*L<w) :
    2^(w-L) ∣ Y/2^L+1+s := by
  have high := H.high
  rw [val,←add_assoc] at high
  have d := (pow_dvd_pow 2 (show L≤w by omega)).trans high
  obtain ⟨a,eq⟩ := (Nat.dvd_add_left (dvd_mul_right (2^L) s)).mp d
  have vp' : 16≤2^v := Nat.pow_le_pow_right (by decide : 0<2) vp
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show v+1≤L by omega)
  rw [pow_succ] at p
  have ap : 0<a := by
    by_contra! no
    rw [show a=0 by omega,mul_zero] at eq
    omega
  have cut : Y/2^L+1=a := by
    have split : Y=2^L-(1+2^v)+2^L*(a-1) := by
      have := Nat.le_mul_of_pos_right (2^L) ap
      rw [Nat.mul_sub,mul_one]
      omega
    rw [split,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (show 2^L-(1+2^v)<2^L by omega)]
    omega
  rw [eq,←mul_add] at high
  rw [cut]
  apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^L)
  rw [←pow_add,Nat.add_sub_of_le (by omega)]
  exact high

#print axioms delphinium_top

end FiveSeedForest
