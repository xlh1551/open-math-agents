import TradescantiaWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem trd_prime (bad : PoppyBad e d) (L : 65536≤e) (pr : jncPrimitive p)
    (sz : p≤61) (room : p-2≤z) (dv : 2^z∣d-1) : p∣d-1 :=
  ursinia_gap bad pr.1 pr.2.1 (by omega) (jnc_cycle pr)
    (show (d-1)/2^0=d-1 by simp) ((pow_dvd_pow 2 room).trans dv)

theorem trd_primes (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t-2)=2^(t-2)) :
    2^11∣d-1 ∧ 143∣d-1 ∧ (120≤t → 2^59∣d-1 ∧ 61∣d-1) := by
  obtain ⟨low,res⟩ := trd_low bad H tp tr er head
  have dv : 2^11∣d-1 := by
    apply trd_reach H tp low res (i:=0) (s:=21) (by omega) (by decide)
    simp only [pow_zero,Nat.mod_one]
    exact trd_short
  have el := trd_prime bad H.large (p:=11) (by unfold jncPrimitive;decide +kernel)
    (by decide) (by decide : 11-2≤11) dv
  have th := trd_prime bad H.large (p:=13) (by unfold jncPrimitive;decide +kernel)
    (by decide) (by decide : 13-2≤11) dv
  refine ⟨dv,(show Nat.Coprime 11 13 by decide).mul_dvd_of_dvd_of_dvd el th,?_⟩
  intro big
  have lg : 2^59∣d-1 := by
    apply trd_reach H tp low res (i:=0) (s:=117) (by omega) (by decide)
    simp only [pow_zero,Nat.mod_one]
    exact trd_long
  exact ⟨lg,trd_prime bad H.large (by unfold jncPrimitive;decide +kernel)
    le_rfl (by decide : 61-2≤59) lg⟩

#print axioms trd_prime
#print axioms trd_primes

end FiveSeedForest
