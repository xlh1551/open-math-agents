import SorrelWords
import Mathlib.Tactic.LinearCombination

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem sorrel_index_order {q m : ℕ} (mo : Odd m) (dv : q∣2^m+1) : orderOf (-2:ZMod q)∣m := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  apply orderOf_dvd_of_pow_eq_one
  rw [mo.neg_pow]
  linear_combination -z
theorem sorrel_fir_order {a p : ℕ} (ap : a.Prime) (odd : Odd a) (pp : p.Prime)
    (hit : p∣2^a+1) (ne : p≠3) : a∣p-1 := by
  have p2 : p≠2 := by
    rintro rfl
    have := dvd_pow_self 2 ap.ne_zero
    omega
  let : Fact p.Prime := ⟨pp⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    change ¬((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact fun dv => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv)
  have ord : orderOf (-2:ZMod p)=a := by
    apply ((Nat.dvd_prime ap).mp (sorrel_index_order odd hit)).resolve_left
    intro one
    have z := orderOf_eq_one_iff.mp one
    have dvd : p∣3 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination -z
    exact ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp dvd)
  have dv := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr nz)
  rw [ord] at dv
  exact dv

theorem sorrel_mod (ep : e.Prime) (odd : Odd e) (dv : f∣2^e+1) (ne : ¬3∣f) :
    f ≡ 1 [MOD e] := by
  induction f using Nat.strong_induction_on with
  | h f ih =>
    by_cases one : f=1
    · rw [one]
    have pos : 0<f := Nat.pos_of_ne_zero (fun z => ne (z ▸ dvd_zero 3))
    have pp := Nat.minFac_prime one
    obtain ⟨g,fac⟩ := Nat.minFac_dvd f
    have dp : f.minFac∣f := Nat.minFac_dvd f
    have dg : g∣f := ⟨f.minFac,by rw [mul_comm];exact fac⟩
    have hit := sorrel_fir_order ep odd pp (dp.trans dv) (fun eq => ne (eq ▸ dp))
    have pm : f.minFac ≡ 1 [MOD e] := ((Nat.modEq_iff_dvd' pp.one_lt.le).mpr hit).symm
    have gp : 0<g := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at fac;omega)
    have lt : g<f := by
      have := Nat.mul_lt_mul_of_pos_right pp.one_lt gp
      rw [one_mul] at this
      omega
    have gm := ih g lt (dg.trans dv) (fun h => ne (h.trans dg))
    calc
      f = f.minFac*g := fac
      _ ≡ 1 [MOD e] := by simpa only [mul_one] using pm.mul gm

theorem sorrel_pair (ep : e.Prime) (odd : Odd e) (df : d*f=2^e+1) (ne : ¬3∣f) :
    d ≡ 3 [MOD e] ∧ f ≡ 1 [MOD e] := by
  have fm := sorrel_mod ep odd (show f∣2^e+1 by rw [←df];exact dvd_mul_left _ _) ne
  have fer := Nat.ModEq.pow_card_sub_one_eq_one ep (Nat.coprime_two_left.mpr odd)
  have both : d*f ≡ 3 [MOD e] := by
    have z := (fer.mul_right 2).add_right 1
    rw [←pow_succ,Nat.sub_add_cancel ep.one_lt.le,one_mul] at z
    rw [df];exact z
  have dm := (fm.symm.mul_left d).trans both
  rw [mul_one] at dm
  exact ⟨dm,fm⟩

#print axioms sorrel_index_order
#print axioms sorrel_fir_order
#print axioms sorrel_mod
#print axioms sorrel_pair

end FiveSeedForest
