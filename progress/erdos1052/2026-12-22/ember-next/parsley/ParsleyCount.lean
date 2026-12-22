import ParsleyData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem parsley_growth (high : 40≤s) : (9*(s-12))^5<2^s := by
  induction s,high using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have a : 16*(9*(s+1-12))≤17*(9*(s-12)) := by omega
    have h := Nat.pow_le_pow_left a 5
    rw [mul_pow 16,mul_pow 17] at h
    rw [pow_succ 2 s]
    omega

theorem parsley_five (bad : PoppyBad e d) (gt : 1<p) (dv : p∣e) (large : 2^40≤e) :
    e<p^5 := by
  by_contra! le
  have high : 40≤Nat.log 2 e :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr large
  let a := max 225 p
  have lim := parsley_factor bad gt dv (le_max_left _ _) (le_max_right _ _)
  change e<9*a^4*(Nat.log 2 e-12) at lim
  rw [mul_right_comm 9] at lim
  have low : a≤9*(Nat.log 2 e-12) := by
    rcases le_total p 225 with sm|big
    · unfold a;omega
    have pow : a^5≤e := by unfold a;rw [max_eq_right big];exact le
    rw [pow_succ'] at pow
    exact (Nat.lt_of_mul_lt_mul_right (pow.trans_lt lim)).le
  have step := lim.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 4))
  rw [←pow_succ'] at step
  exact step.not_ge ((parsley_growth high).le.trans (Nat.pow_log_le_self 2 (by omega)))

theorem parsley_four (bad : PoppyBad e d) (large : 2^40≤e) : e<e.minFac^5 := by
  have hp := Nat.minFac_prime (show e≠1 by omega)
  exact parsley_five bad hp.one_lt (Nat.minFac_dvd e) large

#print axioms parsley_growth
#print axioms parsley_five
#print axioms parsley_four

end FiveSeedForest
