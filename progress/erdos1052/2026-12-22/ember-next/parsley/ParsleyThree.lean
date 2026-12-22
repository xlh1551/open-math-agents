import ParsleyWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem parsley_three (bad : PoppyBad e d) (gt : 1<p) (dv : p∣e) (large : 2^33≤e)
    (band : e≤2*bayWidth d+25*Nat.log 2 e) : e<p^3 := by
  by_contra! le
  have high : 33≤Nat.log 2 e :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr large
  let a := max 225 p
  have lim := parsley_window bad gt dv (le_max_left _ _) (le_max_right _ _) (by omega) band
  change e≤62*Nat.log 2 e*a^2 at lim
  have low : a≤62*Nat.log 2 e := by
    rcases le_total p 225 with sm|big
    · unfold a;omega
    have pow : a^3≤e := by unfold a;rw [max_eq_right big];exact le
    rw [pow_succ'] at pow
    exact Nat.le_of_mul_le_mul_right (pow.trans lim) (by unfold a;positivity)
  have step := lim.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2))
  rw [←pow_succ'] at step
  exact (parsley_cube_growth high).not_ge ((Nat.pow_log_le_self 2 (by omega)).trans step)

theorem parsley_count (pos : 1<e) (bound : e<e.minFac^k) :
    e.primeFactorsList.length<k := by
  have l := List.pow_card_le_prod e.primeFactorsList e.minFac
    (fun _ h => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
      (Nat.dvd_of_mem_primeFactorsList h))
  rw [Nat.prod_primeFactorsList (by omega : e≠0)] at l
  exact (Nat.pow_lt_pow_iff_right (Nat.minFac_prime (by omega : e≠1)).one_lt).mp
    (l.trans_lt bound)

theorem parsley_two (bad : PoppyBad e d) (large : 2^33≤e)
    (band : e≤2*bayWidth d+25*Nat.log 2 e) : e.primeFactorsList.length≤2 := by
  have hp := Nat.minFac_prime (show e≠1 by omega)
  exact Nat.le_of_lt_succ (parsley_count (by omega)
    (parsley_three bad hp.one_lt (Nat.minFac_dvd e) large band))

theorem parsley_four_count (bad : PoppyBad e d) (large : 2^40≤e) :
    e.primeFactorsList.length≤4 :=
  Nat.le_of_lt_succ (parsley_count (by omega) (parsley_four bad large))

#print axioms parsley_three
#print axioms parsley_count
#print axioms parsley_two
#print axioms parsley_four_count

end FiveSeedForest
