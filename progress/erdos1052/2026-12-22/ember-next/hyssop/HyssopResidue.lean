import HyssopSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hyssop_phase (large : 3≤a) (form : e+1=2^a) (res : e%6=1) :
    (a%4=1 ∧ e%120=31) ∨ (a%4=3 ∧ e%120=7) := by
  have va := nerine_cycle a
  have ea : 8∣2^a := pow_dvd_pow 2 large
  have ha := Nat.mod_lt a (by decide : 0<4)
  interval_cases a%4 <;> norm_num at va <;> omega

theorem hyssop_phase_k (par : r%2=0) (eq : k+2=2^r) : k%15=14 ∨ k%15=2 := by
  have vr := nerine_cycle r
  rcases (show r%4=0 ∨ r%4=2 by omega) with x|x <;> rw [x] at vr <;> norm_num at vr <;> omega

theorem hyssop_code (H : GingerRecord e d j h u g m q k)
    (large : 3≤a) (form : e+1=2^a) (res : e%6=1)
    (range : u=a+r) (eq : k+2=2^r) : a%4=3 ∧ m%4=3 ∧ e%8=7 := by
  have phase := hyssop_phase large form res
  have sp := H.witness.lower.split
  have kr := hyssop_phase_k (by omega : r%2=0) eq
  have key := H.witness.exactK.trans (xenon_reduce e u).symm
  have bits : a%4=3 ∧ u%8=7 ∧ e%120=7 := by
    have opts : u%8=1 ∨ u%8=3 ∨ u%8=5 ∨ u%8=7 := by omega
    clear * - phase opts key kr
    rcases phase with ⟨v,s⟩|⟨v,s⟩ <;> rcases opts with o|o|o|o <;>
      rw [s,o] at key <;> norm_num [xenonK,xenonTerm,xenonSign] at key <;> omega
  have := H.odd
  have := H.grade
  have := H.scale
  omega

#print axioms hyssop_phase
#print axioms hyssop_phase_k
#print axioms hyssop_code

end FiveSeedForest
