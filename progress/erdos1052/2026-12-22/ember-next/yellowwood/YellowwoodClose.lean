import YellowwoodRow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yellow_close (one : YlangRow e d s r q k z) (two : YlangRow f x s r p l z)
    (top : YellowTop (s+yellowK r) t X q) (alt : YellowTop (s+yellowK r) t X p)
    (span : f<e+2^b) (room : b+r≤s+yellowK r) :
    k<l+2^(yellowK r+3) := by
  have diff := yellow_variation alt top
  have lo : 2^s≤e := by
    rw [one.scale]
    exact Nat.pow_log_le_self 2 one.odd.pos.ne'
  have eq : q+e*k=p+f*l := by have := one.eq;have := two.eq;omega
  have top' := Nat.mul_le_mul_right l span.le
  rw [add_mul] at top'
  have up : 2^b*l≤2*2^(s+yellowK r) := by
    apply (Nat.mul_le_mul_left _ two.size.le).trans
    rw [←pow_add,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! bad
  have high := Nat.mul_le_mul_left e bad
  rw [mul_add] at high
  have low := Nat.mul_le_mul_right (2^(yellowK r+3)) lo
  rw [←pow_add,←add_assoc,pow_add 2 (s+yellowK r) 3] at low
  have pos : 0<2^(s+yellowK r) := by positivity
  norm_num at low
  omega

theorem yellow_same (one : YlangRow e d s r q k z) (two : YlangRow f x s r p l z)
    (top : YellowTop (s+yellowK r) t X q) (alt : YellowTop (s+yellowK r) t X p)
    (span : f<e+2^b) (rev : e<f+2^b) (room : b+r≤s+yellowK r)
    (key : yellowKey r k=yellowKey r l) : k=l := by
  have km : k ≡ l [MOD 2^(yellowK r+3)] := Nat.add_left_cancel key
  exact Nat.le_antisymm (km.le_of_lt_add (yellow_close one two top alt span room))
    (km.symm.le_of_lt_add (yellow_close two one alt top rev room))

#print axioms yellow_close
#print axioms yellow_same

end FiveSeedForest
