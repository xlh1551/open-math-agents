import AspenStart

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem aspen_base (odd : Odd q) (big : 1<q) :
    ∃h t : ℕ, 0<h ∧ ¬q∣t ∧ 2^(Nat.totient q)=1+q^h*t ∧ h<q := by
  let r := Nat.totient q
  have rp : 0<r := Nat.totient_pos.mpr (by omega)
  have high : 1<2^r := one_lt_pow₀ (by decide) (by omega)
  have hit : 2^r ≡ 1 [MOD q] := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)
  have dv : q∣2^r-1 := (Nat.modEq_iff_dvd' high.le).mp hit.symm
  have pos : 2^r-1≠0 := by omega
  let h := padicValNat q (2^r-1)
  let t := Nat.divMaxPow (2^r-1) q
  have start : 0<h := (Nat.pow_dvd_iff_le_padicValNat big.ne' pos).mp (by rwa [pow_one])
  have nd : ¬q∣t := Nat.not_dvd_divMaxPow big pos
  have eq : 2^r=1+q^h*t := by unfold h t;rw [Nat.pow_padicValNat_mul_divMaxPow];omega
  have tp : 0<t := Nat.pos_of_ne_zero (fun z => nd (z ▸ dvd_zero q))
  have low : q^h<2^r := by have := Nat.le_mul_of_pos_right (q^h) tp;omega
  have cap := low.trans_le (Nat.pow_le_pow_right (by decide) (Nat.totient_le q))
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by omega : 2≤q) h).trans_lt cap)
  exact ⟨h,t,start,nd,eq,hh⟩

theorem aspen_lift (odd : Odd q) (big : 1<q) (k : ℕ) :
    ∃h t : ℕ, k<h ∧ h<q+k ∧ ¬q∣t ∧ 2^(Nat.totient q*q^k)=1+q^h*t := by
  induction k with
  | zero =>
    obtain ⟨h,t,start,nd,eq,cap⟩ := aspen_base odd big
    exact ⟨h,t,start,cap,nd,by simpa using eq⟩
  | succ k ih =>
    obtain ⟨h,t,start,cap,nd,eq⟩ := ih
    obtain ⟨z,nz,done⟩ := aspen_rise odd big (by omega : 0<h) eq nd
    exact ⟨h+1,z,by omega,by omega,nz,by rw [pow_succ q k,←mul_assoc];exact done⟩

theorem aspen_peel (odd : Odd q) (small : 0<M) (cap : M<3^(k+1)) (dv : q^n∣M*x) :
    q^n∣q^k*x := by
  induction k generalizing M x with
  | zero =>
    rw [pow_zero,one_mul]
    rcases (show M=1 ∨ M=2 by omega) with e|e
    · simpa [e] using dv
    rw [e] at dv
    exact ((Nat.coprime_two_right.mpr odd).pow_left n).dvd_of_dvd_mul_left dv
  | succ k ih =>
    by_cases cop : q.Coprime M
    · exact dvd_mul_of_dvd_right ((cop.pow_left n).dvd_of_dvd_mul_left dv) _
    let g := q.gcd M
    have gp : 0<g := Nat.gcd_pos_of_pos_right q small
    have gl : 3≤g := by
      change g≠1 at cop
      have gd : g∣q := Nat.gcd_dvd_left q M
      have := Nat.odd_iff.mp odd
      by_contra! bad
      rw [show g=2 by omega] at gd
      omega
    obtain ⟨b,hb⟩ := Nat.gcd_dvd_right q M
    obtain ⟨c,hc⟩ := Nat.gcd_dvd_left q M
    change M=g*b at hb
    change q=g*c at hc
    have bp : 0<b := by by_contra! bad; rw [show b=0 by omega,mul_zero] at hb;omega
    have bs : b<3^(k+1) := by
      rw [pow_succ _ (k+1)] at cap
      have := Nat.mul_le_mul_right b gl
      omega
    have more : q^n∣b*(q*x) := by
      rw [show b*(q*x)=M*x*c by rw [hb,hc];ring]
      exact dvd_mul_of_dvd_left dv _
    rw [pow_succ,mul_assoc]
    exact ih bp bs more

#print axioms aspen_base
#print axioms aspen_lift
#print axioms aspen_peel

end FiveSeedForest
