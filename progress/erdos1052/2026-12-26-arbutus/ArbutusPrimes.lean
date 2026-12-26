import ArbutusWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem arb_power (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)) :
    2^24∣d-1 := by
  obtain ⟨low,res⟩ := arb_low bad H (by omega) head
  apply arb_reach bad H (by omega) low res (i:=0) (s:=65) (by omega) (by decide)
  simp only [pow_zero,Nat.mod_one]
  exact arb_check

theorem arb_primes (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)) :
    2^24∣d-1 ∧ 2717∣d-1 := by
  have dv := arb_power bad H tp head
  have el := trd_prime bad H.large (p:=11) (by unfold jncPrimitive;decide +kernel)
    (by decide) (by decide : 11-2≤24) dv
  have th := trd_prime bad H.large (p:=13) (by unfold jncPrimitive;decide +kernel)
    (by decide) (by decide : 13-2≤24) dv
  have ni := trd_prime bad H.large (p:=19) (by unfold jncPrimitive;decide +kernel)
    (by decide) (by decide : 19-2≤24) dv
  have both : 143∣d-1 := (show Nat.Coprime 11 13 by decide).mul_dvd_of_dvd_of_dvd el th
  exact ⟨dv,(show Nat.Coprime 143 19 by decide).mul_dvd_of_dvd_of_dvd both ni⟩

#print axioms arb_power
#print axioms arb_primes

end FiveSeedForest
