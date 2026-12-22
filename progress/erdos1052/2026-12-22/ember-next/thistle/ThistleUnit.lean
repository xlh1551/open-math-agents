import ThistleBelow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thistle_unit (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w 1 n X v L Y) (gap : g≤u) : False := by
  have split := T.split
  have time := T.time
  have small := T.small
  have yp := T.oy.pos
  have pay := T.pay
  norm_num at pay
  have sum := T.sum
  have nu : n<u := by
    by_contra! high
    have dv : 2^u∣1+L := by
      have all : 2^u∣(1+L)+2^n*X := by
        rw [show 1+L+2^n*X=d+L by omega,sum];exact dvd_mul_right _ _
      exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (pow_dvd_pow 2 high) X)).mpr all
    have := Nat.le_of_dvd (by omega : 0<1+L) dv
    have := H.upper
    have := Nat.pow_le_pow_right (by decide : 0<2) (show m≤u by have := H.scale;omega)
    omega
  have eq : d-1=2^n*X := by omega
  have ox := thistle_odd (thistle_strip H.legal eq) T.ox
  have cut : (d-1)/2^u=Y-1 := by
    have id : d-1=2^u-1-L+2^u*(Y-1) := by
      have le := Nat.le_mul_of_pos_right (2^u) yp
      rw [Nat.mul_sub,mul_one];omega
    rw [id,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega),zero_add]
  have dist : n+4≤u := by
    rw [eq,show u=n+(u-n) by omega,pow_add,←Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (by positivity)] at cut
    have oy := Nat.odd_iff.mp T.oy
    by_contra! close
    have : u-n=1 ∨ u-n=2 ∨ u-n=3 := by omega
    rcases this with a|a|a <;> rw [a] at cut <;> norm_num at cut <;> omega
  apply thistle_below H T (by have := H.room;omega) (by omega)
  rw [eq]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _

#print axioms thistle_unit

end FiveSeedForest
