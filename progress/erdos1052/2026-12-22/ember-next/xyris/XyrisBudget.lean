import XyrisNodes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xyris_budget (H : PeonyLower e d a h u q)
    (bits : xyrisBits (2^a-d)≤N) :
    2*a≤N*(N+1)+2*xyrisBits (q*(2^a-d)) := by
  let D := 2^a-d
  have eq : 2^u*D^2+q*D+1=q*2^a := by
    have t := congrArg (fun i : ℕ => q*i) (show D+d=2^a by unfold D;have := H.below;omega)
    have first : 2^u*D^2+1=d*q := H.first
    nlinarith only [t,first]
  have qp : 0<q := by by_contra! no;rw [show q=0 by omega,zero_mul] at eq;omega
  have low := xyris_ones qp a
  rw [←eq,Nat.add_sub_cancel] at low
  have up := xyris_add (2^u*D^2) (q*D)
  rw [xyris_pow] at up
  have sqr := (xyris_square D).trans (Nat.mul_le_mul bits (Nat.add_le_add_right bits 1))
  change 2*a≤N*(N+1)+2*xyrisBits (q*D)
  omega

theorem xyris_width (D : ℕ) (pos : 0<q*D) (cap : q*2^(2*h)<2^(a+u+3))
    (near : D*2^h≤2*2^a) (split : e=2*a+u) :
    xyrisBits (q*D)+3*h≤e+4 := by
  have hp : 0<D := Nat.pos_of_mul_pos_left pos
  have mul : q*D*2^(3*h)<2^(e+4) := by
    calc
      _ = q*2^(2*h)*(D*2^h) := by rw [show 3*h=2*h+h by omega,pow_add];ring
      _ < 2^(a+u+3)*(2*2^a) := Nat.mul_lt_mul_of_lt_of_le cap near (by positivity)
      _ = _ := by rw [←pow_succ',←pow_add];congr 1;omega
  obtain ⟨le,small⟩ := rose_exp pos mul
  have := xyris_upper small
  omega

#print axioms xyris_budget
#print axioms xyris_width

end FiveSeedForest
