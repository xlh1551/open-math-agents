import DaphneTests

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dph_base (R : BtlRun e d u g m t f x q a) : dphB d a 3=0 := by
  have rm := (crn_endpoint R).1
  have tp := R.tp
  have lb := R.lb
  have v0 := (dph_init R).2
  have l1 := (dph_low (i:=1) R (by omega)).1
  have t1 := (dph_bits (i:=0) R (by omega)).2
  norm_num [v0] at t1
  have v1 : dphV q m a 1=0 := by
    rcases t1 with h|h
    · exact h
    rw [h] at l1
    contradiction
  have l2 := (dph_low (i:=2) R (by omega)).1
  have t2 := (dph_bits (i:=1) R (by omega)).2
  norm_num [v1] at t2
  have v2 : dphV q m a 2=0 := by
    rcases t2 with h|h
    · exact h
    rw [h] at l2
    contradiction
  have l3 := (dph_low (i:=3) R (by omega)).1
  have t3 := (dph_bits (i:=2) R (by omega)).2
  norm_num [v2] at t3
  have v3 : dphV q m a 3=0 := by
    rcases t3 with h|h
    · exact h
    rw [h] at l3
    contradiction
  have t4 := (dph_bits (i:=3) R (by omega)).2
  norm_num [v3] at t4
  have v4 : dphV q m a 4≤1 := by
    omega
  have narrow := dph_narrow (i:=4) R (by omega) (by omega)
  have t5 := (dph_bits (i:=3) R (by omega)).1
  have high := (dph_high (i:=4) R (by omega)).1
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at high
  norm_num at t5
  clear * - t5 narrow high v4
  omega

theorem dph_long (R : BtlRun e d u g m t f x q a) (deep : 4*a+4≤m) : False := by
  have dv := (btl_phase R).2.1
  have fit : 3*a+2+(a+2)≤m := by omega
  have diff := dph_wide R deep (dph_base R)
  have high := (dph_high R fit).1
  have low := (dph_low R fit).1
  rw [show (1+(a+2))%12=3 by omega] at low
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at high low
  clear * - diff high low
  omega

#print axioms dph_base
#print axioms dph_long

end FiveSeedForest
