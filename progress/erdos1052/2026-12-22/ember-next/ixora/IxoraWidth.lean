import IxoraHigh

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem ixora_width (bad : PoppyBad e d)
    (H : HeatherRecord e d (bayWidth d) (bayHeight d) u v m q k r) :
    3*u≤bayWidth d ∧ 1<q := by
  have split := H.lower.split
  have width := (quill_facts bad).2.2.2.1
  unfold elmDistance at width
  refine ⟨by omega,?_⟩
  have ht : 4*bayHeight d≤e+1 := by
    obtain ⟨n,S,D,free,rfl,_⟩ := bad
    exact fern_candidate D free
  have pos := H.far
  have time := H.time
  have step := Nat.mul_le_mul_left (2^u) (Nat.pow_le_pow_left H.lower.low 2)
  rw [←pow_mul,←pow_add] at step
  have le := (Nat.pow_le_pow_right (by decide : 0<2)
    (show bayWidth d≤u+(bayWidth d-bayHeight d)*2 by omega)).trans step
  have eq := H.lower.first
  have base := H.lower.below
  by_contra! no
  have := Nat.mul_le_mul_left d no
  omega

theorem ixora_gap (H : HeatherRecord e d j h u v m q k r)
    (cp : 0<c) (exactk : c*k=2*r.natAbs^2) :
    u≤Nat.log 2 e+17 ∧ m≤Nat.log 2 e+2 := by
  have small : r.natAbs≤180 := by have := abs_le.mp H.sm;omega
  have := Nat.pow_le_pow_left small 2
  have := Nat.le_mul_of_pos_left k cp
  have := H.lowerK
  have bd : 2^(u-Nat.log 2 e)<2^18 := by omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp bd
  have := H.cap
  omega

#print axioms ixora_width
#print axioms ixora_gap

end FiveSeedForest
