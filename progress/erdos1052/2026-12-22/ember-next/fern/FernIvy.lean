import FernSharp

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_mod {v : ℕ} (legal : Ivy v) : v%15=0 := by
  induction legal <;> omega

theorem fern_ivy (legal : Ivy (d-1)) (big : 1<d) (odd : Odd e)
    (dvd : d∣2^e+1) : d%8=1 ∧ d%3=1 ∧ 121≤d := by
  have notwo : ∀w∈ivyBase 6,w%8≠2 := by decide +kernel
  have := notwo _ (ivy_base legal 6)
  have := fern_mod legal
  have := fern_divisor odd dvd
  omega

theorem fern_below (legal : Ivy (d-1)) (big : 25≤d) (close : 4*elmDistance d (2^a)<d)
    (res : d%8=1) : d<2^a := by
  unfold elmDistance at close
  have ap : 0<a := by by_contra! no;rw [show a=0 by omega] at close;omega
  have ev := dvd_pow_self 2 ap.ne'
  by_contra! up
  have pow : 2^a=2*2^(a-1) := by rw [←pow_succ',Nat.sub_add_cancel ap]
  have nz : 0<2^(a-1) := by positivity
  have div : (d-1)/2^(a-1)=2 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul nz).mpr (by omega))
    exact (Nat.le_div_iff_mul_le nz).mpr (by omega)
  have no : 2∉ivyWords 5 := by decide +kernel
  have hit := ivy_words legal 5 (a-1)
  rw [div] at hit
  exact no hit

#print axioms fern_mod
#print axioms fern_ivy
#print axioms fern_below

end FiveSeedForest
