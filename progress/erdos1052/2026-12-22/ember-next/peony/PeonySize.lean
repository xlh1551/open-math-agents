import PeonySign
import Mathlib.Tactic.GCongr

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem peony_distinct (small : t≤1) :
    peonyA (2^t) V W ≠ peonyB (2^t) U V W := by
  unfold peonyA peonyB
  interval_cases t <;> ring_nf <;> omega

theorem peony_sum (low : 1≤R) (wp : 1≤W) (small : T≤2) :
    peonyA T (2*R-1) W+peonyB T (R+1) (2*R-1) W < 2^12*W^3*R^4 := by
  unfold peonyA peonyB
  have rw0 : 1≤W^3*R^4 := by have : 0<W := wp;have : 0<R := low;exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have rw1 : W*R≤W^3*R^4 := Nat.mul_le_mul
    (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
  have rw2 : W^2*R^2≤W^3*R^4 := Nat.mul_le_mul
    (Nat.pow_le_pow_right wp (by decide)) (Nat.pow_le_pow_right low (by decide))
  have one : 2*R-1≤2*R := by omega
  have two : R+1≤2*R := by omega
  calc
    _ ≤ 81*2^3+144*(2*R)^2*2*W^2+(216*(2*R)*2^2*W+16*(2*R)^4*W^3) := by gcongr
    _ < 2^12*W^3*R^4 := by linarith only [rw0,rw1,rw2]

theorem peony_size (H : PeonyLower e d a h u q) (ep : e.Prime) (odd : Odd e)
    (ne : ¬3∣d) (le : e≤3*a) (rp : 0<R)
    (eq : (2^a-d)^3+2^(3*a-e)=d*R) (scale : 2*w+8*a=(e-1)*3+2*t)
    (small : t≤1) :
    e<2^12*(2^w)^3*R^4 := by
  let A := peonyA (2^t) (2*R-1) (2^w)
  let B := peonyB (2^t) (R+1) (2*R-1) (2^w)
  have ap : 0<A := by unfold A peonyA;positivity
  have cmp : e≤A+B := by
    by_contra! no
    rcases peony_congruence H ep odd ne le rp eq scale with pos|neg
    · exact peony_distinct small (pos.eq_of_lt_of_lt (by change A<e;omega) (by change B<e;omega))
    have := Nat.le_of_dvd (show 0<A+B by omega) (Nat.modEq_zero_iff_dvd.mp neg)
    omega
  exact cmp.trans_lt (peony_sum rp (show 1≤2^w from Nat.one_le_iff_ne_zero.mpr (by positivity))
    (Nat.pow_le_pow_right (by decide : 0<2) small))

#print axioms peony_distinct
#print axioms peony_sum
#print axioms peony_size

end FiveSeedForest
