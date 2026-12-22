import FactorCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem factor_window (bad : PoppyBad e d) (low : 1777≤p) (index : e=p*r)
    (log : 32≤Nat.log 2 e) (band : 4*e≤8*bayWidth d+27*Nat.log 2 e) :
    r≤62*Nat.log 2 e*p := by
  have dvd : p∣e := ⟨r,index⟩
  obtain ⟨n,len⟩ := (sedge_index bad (by omega) dvd).2.1
  have step := (sedge_raw bad (by omega) index len).1
  let s := Nat.log 2 e
  let w := max (elmDistance e (2*bayWidth d)) s
  have width : 4*w≤27*s := by
    obtain ⟨cap,high⟩ := poppy_width bad
    unfold w s
    unfold elmDistance at high ⊢
    by_cases h : e<2*bayWidth d
    · have := high h
      omega
    omega
  have a : 3*(10+w*4)≤82*s := by unfold s at *;omega
  have b : 82*(9*((n+1)/2+1))≤186*p := by omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  calc
    _ ≤ 3*((10+w*4)*(9*((n+1)/2+1))) := Nat.mul_le_mul_left _ step
    _ = 3*(10+w*4)*(9*((n+1)/2+1)) := by ring
    _ ≤ 82*s*(9*((n+1)/2+1)) := Nat.mul_le_mul_right _ a
    _ = s*(82*(9*((n+1)/2+1))) := by ring
    _ ≤ s*(186*p) := Nat.mul_le_mul_left _ b
    _ = _ := by unfold s;ring

theorem factor_contradiction (bad : PoppyBad e d) (index : e=e.minFac*r)
    (large : 1<r) (np : ¬r.Prime) (band : 32≤Nat.log 2 e → 4*e≤8*bayWidth d+27*Nat.log 2 e) :
    False := by
  have big := (quill_facts bad).2.2.1
  have hp := Nat.minFac_prime (show e≠1 by omega)
  have low := (factor_first bad hp (Nat.minFac_dvd e)).1
  obtain ⟨le,high⟩ := factor_second bad index large
  have square := Nat.minFac_sq_le_self (show 0<r by omega) np
  have lg : 32≤Nat.log 2 e := by
    apply (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr
    have lb := Nat.mul_le_mul low ((Nat.pow_le_pow_left high 2).trans square)
    exact (show 2^32≤1777*1987^2 by decide).trans (lb.trans_eq index.symm)
  have bound := factor_window bad low index lg (band lg)
  have lo' : r.minFac≤62*Nat.log 2 e := by
    apply Nat.le_of_mul_le_mul_right _ hp.pos
    apply le_trans _ bound
    apply le_trans _ square
    rw [pow_two]
    exact Nat.mul_le_mul_left _ le
  have upper : e≤(62*Nat.log 2 e)^3 := by
    apply index.le.trans
    apply (Nat.mul_le_mul (le.trans lo') (bound.trans
      (Nat.mul_le_mul_left _ (le.trans lo')))).trans
    exact le_of_eq (by ring)
  exact (factor_growth (show 33≤Nat.log 2 e by omega)).not_ge
    ((Nat.pow_log_le_self 2 (by omega)).trans upper)

#print axioms factor_window
#print axioms factor_contradiction

end FiveSeedForest
