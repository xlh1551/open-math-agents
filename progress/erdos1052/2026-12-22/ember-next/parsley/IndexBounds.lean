import ParsleyThree
import FactorGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem index_bounds_four (bad : PoppyBad e d) :
    e<e.minFac^5 ∧ e.primeFactorsList.length≤4 := by
  have big := (quill_facts bad).2.2.1
  have hp := Nat.minFac_prime (show e≠1 by omega)
  have low := (factor_first bad hp (Nat.minFac_dvd e)).1
  have lt : e<e.minFac^5 := by
    rcases lt_or_ge e (2^40) with sm|lg
    · exact sm.trans_le ((show 2^40≤1777^5 by decide).trans (Nat.pow_le_pow_left low _))
    exact parsley_four bad lg
  exact ⟨lt,Nat.le_of_lt_succ (parsley_count (by omega) lt)⟩

theorem index_bounds_three (bad : PoppyBad e d) (band : e≤2*bayWidth d+25*Nat.log 2 e) :
    e.Prime ∨ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 1777≤p ∧ 1987≤r ∧ p≤r ∧ e=p*r := by
  have big := (quill_facts bad).2.2.1
  have hp := Nat.minFac_prime (show e≠1 by omega)
  have low := (factor_first bad hp (Nat.minFac_dvd e)).1
  obtain ⟨r,fac⟩ := Nat.minFac_dvd e
  rcases le_or_gt r 1 with small|high
  · have one : r=1 := by
      by_contra! no
      rw [show r=0 by omega,mul_zero] at fac
      omega
    rw [one,mul_one] at fac
    exact Or.inl (fac.symm ▸ hp)
  obtain ⟨le,lo⟩ := factor_second bad fac high
  have pr : r.Prime := by
    by_contra np
    have sq := Nat.minFac_sq_le_self (by omega : 0<r) np
    have large := Nat.mul_le_mul low ((Nat.pow_le_pow_left lo 2).trans sq)
    rw [←fac] at large
    have lg : 32≤Nat.log 2 e :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
    have b := parsley_window bad hp.one_lt (Nat.minFac_dvd e) (by omega : 225≤e.minFac)
      le_rfl lg band
    have t : r.minFac≤62*Nat.log 2 e := by
      have x : r.minFac*e.minFac≤r := by
        apply le_trans _ sq
        rw [pow_two]
        exact Nat.mul_le_mul_left _ le
      have z := (Nat.mul_le_mul_left e.minFac x).trans (fac.symm.le.trans b)
      rw [mul_left_comm,←pow_two] at z
      exact Nat.le_of_mul_le_mul_right z (by have := hp.pos;positivity)
    have hi : 2^33≤e := (Nat.le_log_iff_pow_le (by decide) (by omega)).mp (by omega)
    have limit := parsley_three bad hp.one_lt (Nat.minFac_dvd e) hi band
    have hit := Nat.mul_le_mul_left e.minFac ((Nat.pow_le_pow_left le 2).trans sq)
    rw [←pow_succ',←fac] at hit
    exact limit.not_ge hit
  rw [pr.minFac_eq] at le lo
  exact Or.inr ⟨e.minFac,r,hp,pr,low,lo,le,fac⟩

#print axioms index_bounds_four
#print axioms index_bounds_three

end FiveSeedForest

