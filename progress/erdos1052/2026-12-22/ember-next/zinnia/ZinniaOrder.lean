import ZinniaIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zinnia_order_le (odd : x%2=1) (eq : 2^i*x=2^w*y) : w≤ i := by
  by_contra! high
  obtain ⟨c,hc⟩ := pow_dvd_pow 2 (show i+1≤w by omega)
  rw [hc,pow_succ,mul_assoc,mul_assoc] at eq
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i) eq
  omega

theorem zinnia_close (eq : a+2^i*x=b+2^i*y) (ne : a≠b) : 2^i≤a+b := by
  rcases lt_trichotomy x y with lt|same|gt
  · have le := Nat.mul_le_mul_left (2^i) (show x+1≤y by omega)
    rw [mul_add,mul_one] at le
    omega
  · rw [same] at eq;omega
  · have le := Nat.mul_le_mul_left (2^i) (show y+1≤x by omega)
    rw [mul_add,mul_one] at le
    omega

theorem zinnia_div_gap (eq : a+c=b+d) (ne : a≠b) (lc : 2^i∣c) (ld : 2^i∣d) :
    2^i≤a+b := by
  obtain ⟨x,rfl⟩ := lc
  obtain ⟨y,rfl⟩ := ld
  exact zinnia_close eq ne

#print axioms zinnia_order_le
#print axioms zinnia_close
#print axioms zinnia_div_gap

end FiveSeedForest
