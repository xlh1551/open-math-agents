import FiveNoFiveSuperlinear
import Mathlib.Data.Nat.Sqrt

namespace FiveNoFive
open Finset

private theorem fifth_power_cut {m : ℕ} (hm : 32≤m) : 4*(m+1)^5<2^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => decide
  | succ k ih =>
    have step : (32+k+1+1)^5≤2*(32+k+1)^5 := by ring_nf;omega
    have twice := Nat.mul_lt_mul_of_pos_right ih (by decide : 0<2)
    have lifted := Nat.mul_le_mul_left 4 step
    rw [show 32+(k+1)=32+k+1 by omega,pow_succ 2]
    omega

theorem squarefree_binary_fourth_root {a d : ℕ} (odd : Odd a) (sq : Squarefree (2^a+1))
    (dd : d∣a) (hi : 1048576≤d) :
    ∃q : ℕ, q.Prime ∧ q≠2 ∧ d.sqrt.sqrt*d<q ∧ q∣2^a+1 ∧ orderOf (2:ZMod q)=2*d := by
  let s := d.sqrt
  let m := s.sqrt
  have s1 : s^2≤d := Nat.sqrt_le' _
  have s2 : d<(s+1)^2 := Nat.lt_succ_sqrt' _
  have m1 : m^2≤s := Nat.sqrt_le' _
  have m2 : s<(m+1)^2 := Nat.lt_succ_sqrt' _
  have bot : m^4≤d := calc m^4=(m^2)^2 := by ring
                           _ ≤ s^2 := Nat.pow_le_pow_left m1 2
                           _ ≤ d := s1
  have top : d<(m+1)^4 := calc d<(s+1)^2 := s2
                               _ ≤ ((m+1)^2)^2 := Nat.pow_le_pow_left (by omega) 2
                               _ = _ := by ring
  have m32 : 32≤m := by
    by_contra! small
    have h := Nat.pow_le_pow_left (show m+1≤32 by omega) 4
    omega
  have tot := odd_le_totient_sq (odd.of_dvd_nat dd)
  have mphi : m*m≤d.totient := by
    have h := bot.trans tot
    have h' : (m*m)^2≤d.totient^2 := calc (m*m)^2=m^4 := by ring
                                         _ ≤ _ := h
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp h'
  apply binary_factor_from_size odd sq dd (by omega : 0<d)
  change 4*(m*d)^m < 2^d.totient
  have slot : m*d≤(m+1)^5 := by
    have z := Nat.mul_le_mul (Nat.le_succ m) top.le
    simpa only [pow_succ (m+1) 4,Nat.mul_comm (m+1)] using z
  have four : 4≤4^m := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<4) (show 1≤m by omega)
  calc 4*(m*d)^m ≤ 4^m*((m+1)^5)^m := Nat.mul_le_mul four (Nat.pow_le_pow_left slot m)
       _ = (4*(m+1)^5)^m := (mul_pow ..).symm
       _ < (2^m)^m := Nat.pow_lt_pow_left (fifth_power_cut m32) (by omega : m≠0)
       _ = 2^(m*m) := (pow_mul ..).symm
       _ ≤ _ := Nat.pow_le_pow_right (by decide) mphi

theorem ordinary_fourth_root {n d : ℕ} {S : Finset ℕ} (D : Data n S) (dd : d∣padicValNat 2 n)
    (hi : 1048576≤d) : ∃q∈ordinary n S, d.sqrt.sqrt*d<q ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*d := by
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q,qp,q2,gt,hit,ord⟩ := squarefree_binary_fourth_root odd (seed_squarefree D) dd hi
  have qn := to_n qp q2 (hit.trans (seed D))
  have ns := fun qs => repeated_avoids_seed D qs hit
  exact ⟨q,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩,q2,ns⟩,gt,hit,ord⟩
end FiveNoFive
#print axioms FiveNoFive.squarefree_binary_fourth_root
#print axioms FiveNoFive.ordinary_fourth_root
