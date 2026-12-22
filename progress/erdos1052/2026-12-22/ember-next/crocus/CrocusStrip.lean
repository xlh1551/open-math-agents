import CrocusEstimate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}
variable {q : ℤ}

theorem crocus_strip {x : ℤ} (pos : 0<x) (dvd : (2:ℤ)^m ∣ x)
    (limit : |x|≤2^n) :
    ∃ (b : ℕ) (H : ℤ), m≤b ∧ b≤n ∧ H%2=1 ∧ 0≤H ∧ x=2^b*H := by
  have hp : 0<x.toNat := by omega
  obtain ⟨b,t,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have id : x=2^b*(t:ℤ) := by
    have ez : (x.toNat:ℤ)=2^b*(t:ℤ) := by exact_mod_cast eq
    rwa [Int.toNat_of_nonneg pos.le] at ez
  have ot : (t:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp odd
  have le := crocus_le (show (2:ℤ)^b∣x from ⟨t,id⟩) pos.ne'
  obtain ⟨r,hr⟩ := dvd
  exact ⟨b,t,crocus_order ot (id.symm.trans hr),
    (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp (le.trans limit),ot,by omega,id⟩

theorem crocus_shift (base : CrocusBase j l c L D q C)
    (pos : 1≤W) (bound : |W|≤2^p) (tiny : |T|≤2^(a+p)) (short : a+p<L)
    (dvd : (2:ℤ)^(a+v) ∣ W*D-T) :
    ∃ (b : ℕ) (H : ℤ), a+v≤b ∧ b≤L+p+3 ∧ H%2=1 ∧ 0≤H ∧
      W*D=2^b*H+T ∧ |2^b*H|≤2^(L+p+3) := by
  have dp : 0<D := lt_of_lt_of_le (by positivity) base.low
  have small := tiny.trans_lt (pow_lt_pow_right₀ (by decide : (1:ℤ)<2) short)
  have tp : 0<W*D-T := by
    have := small.trans_le (base.low.trans (le_mul_of_one_le_left dp.le pos))
    exact sub_pos.mpr ((le_abs_self T).trans_lt this)
  have cap : |D|≤2^(L+2) := by rw [abs_of_pos dp];exact base.cap
  have ne := tiny
  rw [←abs_neg T] at ne
  have bd := (crocus_sum (crocus_prod bound cap) ne).trans
    (crocus_pow (by omega : max (p+(L+2)) (a+p)+1 ≤ L+p+3))
  rw [←sub_eq_add_neg] at bd
  obtain ⟨b,H,hb,le,oh,hp,eq⟩ := crocus_strip tp dvd bd
  exact ⟨b,H,hb,le,oh,hp,by omega,by rw [←eq];exact bd⟩

#print axioms crocus_strip
#print axioms crocus_shift

end FiveSeedForest
