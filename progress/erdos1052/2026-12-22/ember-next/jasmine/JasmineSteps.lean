import JasmineSieve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem jasmine_pair (ok : G%3≠2) : jasmineNext (jasmineNext G)=G+48 := by
  unfold jasmineNext
  split_ifs <;> omega

theorem jasmine_two (ok : jasmineFirst e%3≠2) (i : ℕ) :
    jasmineGap e (i+2)=jasmineGap e i+48 := by
  have step : jasmineGap e i%3≠2 := by
    induction i with
    | zero => exact ok
    | succ i ih =>
      rw [jasmineGap]
      unfold jasmineNext
      split <;> omega
  rw [jasmineGap,jasmineGap]
  exact jasmine_pair step

theorem jasmine_reject_height (dv : p∣(e+4-G)/4)
    (lo : 1<p) (hi : p<(e+4-G)/4) : ¬JasminePossible e G := by
  intro yes
  have := yes.1.eq_one_or_self_of_dvd p dv
  omega

theorem jasmine_reject_leaf (dv : p∣2^((e+4-G)/4)-1)
    (lo : 1<p) (hi : p<2^((e+4-G)/4)-1) : ¬JasminePossible e G := by
  intro yes
  have := yes.2.1.eq_one_or_self_of_dvd p dv
  omega

theorem jasmine_cutoff {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (lim : padicValNat 2 n<2^(max 19 (jasmineFirst (padicValNat 2 n)+12))) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have big := cassia_failure D free bad
  have step := ((jasmine_sieve D free 0 (by simp)).resolve_left (Nat.not_le.mpr bad)).2
  rw [jasmineGap] at step
  rcases le_total 19 (jasmineFirst (padicValNat 2 n)+12) with h|h
  · rw [max_eq_right h] at lim
    omega
  rw [max_eq_left h] at lim
  omega

#print axioms jasmine_pair
#print axioms jasmine_two
#print axioms jasmine_reject_height
#print axioms jasmine_reject_leaf
#print axioms jasmine_cutoff

end FiveSeedForest
