import DaphneLong

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dph_tail (R : BtlRun e d u g m t f x q a) (deep : 3*a+2+(i+k)≤m)
    (hit : dphB d a i=0) : dphB d a (i+k)<2^k := by
  induction k with
  | zero => rw [Nat.add_zero,hit];decide
  | succ k ih =>
    rw [←Nat.add_assoc i k 1] at deep ⊢
    have child := (dph_bits R deep).1
    have prev := ih (by omega)
    rw [pow_succ]
    omega

theorem dph_equal (R : BtlRun e d u g m t f x q a) (deep : 3*a+2+i≤m)
    (hit : dphB d a i=dphV q m a i) (start : 6 ≤ i) : dphB d a i<64 := by
  have zero : dphB d a (i-6)=0 := by
    apply crn_word (F:=dphB d a) (s:=1) (l:=i) (dph_init R).1
    · intro j le
      exact (dph_bits R (i:=j) (by omega)).1
    · intro j le
      exact dph_ok R (by omega) (dph_match R deep hit le)
    · omega
    intro j lt _
    omega
  have result := dph_tail (k:=6) R (by omega) zero
  rw [Nat.sub_add_cancel start] at result
  exact result

theorem dph_short (R : BtlRun e d u g m t f x q a) (last : 3*a+2+i=m)
    (ip : i≤a-1) : False := by
  obtain ⟨rm,phase,even⟩ := crn_endpoint R
  have dv := R.dv
  have bot := (dph_repr R last.le).2.1
  rw [last,jsnBottom,Nat.sub_self,pow_zero,Nat.div_one] at bot
  have mult := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 24 ≤ i)) (dphU a)
  have large : 2^24∣dphV q m a i+1 := by omega
  have low := (dph_low R last.le).2.2.2
  rw [last,pavY,Nat.sub_self,pow_zero,Nat.div_one] at low
  have digit := nerine_fifteen R.main.band.legal
  have mod := wei_reduce (by decide : 2^4 ≡ 1 [MOD 15]) (by omega : 0=((1+i)%12)%4)
  rw [pow_zero] at mod
  unfold Nat.ModEq at mod
  have res : dphV q m a i%15=0 := by omega
  have narrow := dph_narrow R ip last.le
  have hit : dphB d a i=dphV q m a i := by
    by_contra! no
    have high := (dph_high R last.le).2.2 (by omega) (by omega)
    omega
  have small := dph_equal R last.le hit (by omega)
  omega

theorem dph_impossible (R : BtlRun e d u g m t f x q a) : False := by
  by_cases deep : 4*a+4≤m
  · exact dph_long R deep
  obtain ⟨rm,phase,_⟩ := crn_endpoint R
  have dv := R.dv
  exact dph_short (i:=m-(3*a+2)) R (by omega) (by omega)

theorem dph_miss (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t) : jsnTop d (bayWidth d) (bayHeight d) (t-1)≠2^(t-1) := by
  intro head
  obtain ⟨a,R⟩ := btl_run bad H tp head
  exact dph_impossible R

#print axioms dph_tail
#print axioms dph_equal
#print axioms dph_short
#print axioms dph_impossible
#print axioms dph_miss

end FiveSeedForest
