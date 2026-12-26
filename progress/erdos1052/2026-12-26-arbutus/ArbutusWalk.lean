import ArbutusSuffix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def arbWalk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,A,B => !arbNode i A B || ((A%2^z == 0) || !(arbPossible 11 i A) ||
      !(arbPossible 13 i A) || !(arbPossible 17 i A))
  | s+1,i,A,B => !arbNode i A B || [0,1].all fun b => [0,1].all fun c =>
      arbWalk z s (i+1) (A+2^i*b) (B+2^i*c)

theorem arb_reach (bad : PoppyBad e d) (H : EndiveRecord e d j h u g m t f x q)
    (tp : 25≤t) (low : (q-1)/2^u=2^(t-3)) (res : ((d-1)/2^u)%15=0)
    (le : i+s≤t-3) (fit : z ≤ i+s)
    (ok : arbWalk z s i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true) : 2^z∣d-1 := by
  induction s generalizing i with
  | zero =>
    rw [arbWalk,arb_node H tp low res (by omega)] at ok
    rw [arb_possible bad (by decide : Nat.Prime 11) (by decide) (by decide) i,
        arb_possible bad (by decide : Nat.Prime 13) (by decide) (by decide) i,
        arb_possible bad (by decide : Nat.Prime 17) (by decide) (by decide) i] at ok
    simp only [Bool.not_true,Bool.false_or,Bool.or_false,beq_iff_eq] at ok
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show z ≤ i by omega))] at ok
    exact Nat.dvd_of_mod_eq_zero ok
  | succ s ih =>
    rw [arbWalk,arb_node H tp low res (by omega)] at ok
    simp only [Bool.not_true,Bool.false_or,List.all_eq_true] at ok
    obtain ⟨b,hb,eb⟩ := lav_child (d-1) i
    obtain ⟨c,hc,ec⟩ := lav_child ((d-1)/2^u) i
    apply ih (i:=i+1) (by omega) (by omega)
    rw [eb,ec]
    exact ok b hb c hc

theorem arb_check : arbWalk 24 65 0 0 0=true := by decide +kernel

#print axioms arb_reach
#print axioms arb_check

end FiveSeedForest
