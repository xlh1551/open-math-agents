import PeonySize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem peony_gain (rp : 0<R) (bd : R*2^(3*h)<2^(2*a+8))
    (cap : e<2^12*(2^w)^3*R^4) (se : 2^s≤e)
    (scale : 2*w+8*a=(e-1)*3+2*t) (small : t≤1) :
    36*h+2*s<9*e+120 := by
  have hr : 3*h<2*a+8 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_left _ rp).trans_lt bd)
  have le : s+3*h*4<12+w*3+(2*a+8)*4 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    calc
      2^(s+3*h*4)=2^s*(2^(3*h))^4 := by rw [pow_add,pow_mul]
      _ < 2^12*(2^w)^3*R^4*(2^(3*h))^4 :=
        Nat.mul_lt_mul_of_pos_right (se.trans_lt cap) (by positivity)
      _ = 2^12*(2^w)^3*(R*2^(3*h))^4 := by rw [mul_pow,mul_assoc (2^12*(2^w)^3)]
      _ < 2^12*(2^w)^3*(2^(2*a+8))^4 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left bd (by decide)) (by positivity)
      _ = 2^(12+w*3+(2*a+8)*4) := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
  omega

theorem peony_three_eighths (H : PeonyLower e d a h u q)
    (ep : e.Prime) (odd : Odd e) (ne : ¬3∣d) (upper : 8*a≤3*e) (se : 2^s≤e) :
    36*h+2*s<9*e+120 := by
  have := nettle_log s
  by_cases high : 4≤h
  · by_cases far : 3*a≤e
    · have := peony_third H far
      omega
    have mid : 2*a<e := by have := H.ha;omega
    have le : e≤3*a := by omega
    obtain ⟨R,rp,eq,bd⟩ := peony_cubic H high mid le
    let w := (3*(e-1)-8*a)/2
    let t := (8*a-3*(e-1))/2
    have scale : 2*w+8*a=(e-1)*3+2*t := by
      unfold w t
      have := Nat.odd_iff.mp odd
      omega
    have small : t≤1 := by unfold t;omega
    exact peony_gain rp bd (peony_size H ep odd ne le rp eq scale small) se scale small
  omega

#print axioms peony_gain
#print axioms peony_three_eighths

end FiveSeedForest
