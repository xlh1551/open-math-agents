import BellflowerPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem bell_contradiction (legal : Ivy (d-1)) (div : T%3=0) (ev : t%2=0) (tp : 0 < t)
    (hit : (d-1)/2^i+2+4*U*T=2^t) : False := by
  have even : 2 ∣ 2^t := dvd_pow_self 2 tp.ne'
  have tv : 3 ∣ 4*U*T := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero div) _
  rw [mul_assoc 4] at hit tv
  have zero : (d-1)/2^i%2=0 := by omega
  have forced := nerine_fifteen (ixora_zero legal zero)
  have rest := bell_even ev
  omega

theorem bell_square (bad : PoppyBad e d) (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (even : bayWidth d%2=0) (T : ℕ) : q≠1+2*T^2 := by
  intro eq
  obtain ⟨i,k,ei,mk,ji,room⟩ := bell_scale bad H even
  have scale := H.scale
  have gap := H.gap
  have large : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ k by omega)
  have size : 2^m=2*(2^k)^2 := by rw [←pow_mul,←pow_succ',mul_comm k 2,mk]
  have lo := bell_quotient H
  have hi := H.upper
  rw [size,eq] at lo hi
  obtain ⟨low,high⟩ := bell_roots large lo hi
  obtain ⟨left,right⟩ := bell_between (by positivity) (by positivity) (by positivity)
    low high (bell_error H room) (bell_balance H.lower ji eq)
  have pref := bell_prefix H.lower.big H.lower.below (by omega) left right
  have div := bell_mod H.legal H.lower.big H.lower.below even (H.lower.first.trans
    (congrArg (d*·) eq))
  exact bell_contradiction H.legal div (by omega) (by omega) pref

#print axioms bell_contradiction
#print axioms bell_square

end FiveSeedForest
