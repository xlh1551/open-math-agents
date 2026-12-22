import SedgeNumeric

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem sedge_index (bad : PoppyBad e d) (gt : 1<p) (dvd : p∣e) :
    13≤p ∧ Odd p ∧ p≤e := by
  have no := reed_exclude bad
  have large := (quill_facts bad).2.2.1
  obtain ⟨n,S,D,_,rfl,_⟩ := bad
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have prime := Nat.minFac_prime (show p≠1 by omega)
  have lt := prime.two_le
  have div := (Nat.minFac_dvd p).trans dvd
  have phase := index_one_mod_six D prime div
  have ne : p.minFac≠7 := fun eq => no (eq ▸ div)
  have le := Nat.minFac_le (show 0<p by omega)
  exact ⟨by omega,odd.of_dvd_nat dvd,Nat.le_of_dvd (by omega) dvd⟩

theorem sedge_log (large : 65536≤e) (p13 : 13≤p) (pe : p≤e)
    (sw : Nat.log 2 e≤w) (fac : e=p*v) (len : p=2*n+1) :
    16*p^4≤1024*(2^w)^4 ∧
    (2^v≤(1024*(2^w)^4)^(9*((n+1)/2+1)) → v≤(10+w*4)*(9*((n+1)/2+1)) ∧ e≤14*p^2*w) := by
  have step := Nat.lt_pow_succ_log_self (by decide : 1<2) e
  have log : 16≤Nat.log 2 e :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (large.trans_lt step : 2^16 < _))
  have lm := step.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ sw))
  rw [pow_succ'] at lm
  constructor
  · have high := Nat.pow_le_pow_left (pe.trans lm.le) 4
    rw [mul_pow] at high
    omega
  intro bound
  rw [show (1024:ℕ)=2^10 by decide,←pow_mul,←pow_add,←pow_mul] at bound
  have hv := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  refine ⟨hv,?_⟩
  have vp : v≤14*p*w := by
    calc
      _ ≤ _ := hv
      _ ≤ (10+w*4)*(3*p) := Nat.mul_le_mul_left _ (by omega)
      _ = p*(30+12*w) := by ring
      _ ≤ p*(14*w) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact fac.le.trans ((Nat.mul_le_mul_left p vp).trans_eq (by ring))

#print axioms sedge_index
#print axioms sedge_log

end FiveSeedForest
