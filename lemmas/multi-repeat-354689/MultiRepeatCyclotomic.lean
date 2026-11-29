import OddFivePolynomialTransfer
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/- The cyclotomic proof extends the odd-index base-two argument in
MersenneOddCyclotomicPrimes to variable bases and indices divisible by four. -/
namespace MultiRepeat
open Polynomial

noncomputable def value (b d : ℕ) := ((cyclotomic d ℤ).eval (b : ℤ)).natAbs

theorem period {b p d : ℕ} (hp : p.Prime) (hd : 0<d) (dv : p∣value b d) :
    orderOf (b:ZMod p) = ordCompl[p] d := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero ((ordCompl[p] d : ℕ):ZMod p) := ⟨fun h => Nat.not_dvd_ordCompl hp hd.ne' ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have root : (cyclotomic d (ZMod p)).IsRoot (b:ZMod p) := by
    simpa only [map_cyclotomic_int] using OddFiveSeeds.root_of_eval_prime (b:=b) (cyclotomic d ℤ) dv
  have f := Nat.ordProj_mul_ordCompl_eq_self d p
  change p^(d.factorization p)*ordCompl[p] d=d at f
  rw [←f] at root
  exact (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp root).eq_orderOf.symm

private theorem base_ne_zero {b p d : ℕ} (hp : p.Prime) (hd : 0<d) (dv : p∣value b d) :
    (b:ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have pos := Nat.pos_of_dvd_of_pos (Nat.ordCompl_dvd d p) hd
  have eq := pow_orderOf_eq_one (b:ZMod p)
  rw [period hp hd dv] at eq
  intro h
  simp [h,zero_pow pos.ne'] at eq

theorem largest {b p d s : ℕ} (hp : p.Prime) (hd : 0<d) (dv : p∣value b d)
    (hs : s.Prime) (sd : s∣d) (ne : s≠p) : s<p := by
  let : Fact p.Prime := ⟨hp⟩
  have cp := Nat.dvd_ordCompl_of_dvd_not_dvd sd (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hs).mp h).symm)
  have lim := ZMod.orderOf_dvd_card_sub_one (base_ne_zero hp hd dv)
  rw [period hp hd dv] at lim
  have := Nat.le_of_dvd (show 0<p-1 by have := hp.two_le;omega) (cp.trans lim)
  omega

private theorem divides_step {b p s : ℕ} (hb : 1<b) (hs : 0<s) (hp : p.Prime) :
    (b^s-1)*value b (s*p) ∣ b^(s*p)-1 := by
  have mem : s∈(s*p).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,by
    nlinarith only [hp.two_le,hs,Nat.mul_le_mul_left s hp.two_le]⟩
  have ev := eval_dvd (x:=(b:ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ mem)
  simp only [eval_mul,eval_sub,eval_X,eval_pow,eval_one] at ev
  have cast1 (j:ℕ) : ((b:ℤ)^j-1).natAbs=b^j-1 := by
    have h : ((b^j-1:ℕ):ℤ)=(b:ℤ)^j-1 := by rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0<b))]; push_cast; rfl
    rw [←h,Int.natAbs_natCast]
  simpa only [Int.natAbs_mul,cast1,value] using Int.natAbs_dvd_natAbs.mpr ev

theorem half_divides {b s : ℕ} (hb : 4≤b) (hs : 0<s) : value b (2*s)∣b^s+1 := by
  exact OddFiveSeeds.eval_divides_plus hb hs _ (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩))

theorem first_power {b p d : ℕ} (hb : 4≤b) (hp : p.Prime) (hd : 0<d)
    (four : 4∣d) (pd : p∣d) (dv : p∣value b d) : (value b d).factorization p ≤ 1 := by
  have big := Nat.le_of_dvd hd four
  have vn : value b d ≠ 0 := by
    have gt := sub_one_lt_natAbs_cyclotomic_eval (n:=d) (q:=b) (by omega) (by omega)
    change b-1<value b d at gt
    omega
  by_cases two : p=2
  · subst p
    obtain ⟨k,rfl⟩ := four
    have hs : 0<2*k := by omega
    have div := half_divides (b:=b) hb hs
    rw [show 2*(2*k)=4*k by omega] at div
    by_contra! bad
    have d4 := (show 4∣value b (4*k) from (Nat.prime_two.pow_dvd_iff_le_factorization vn).2 bad).trans div
    rw [pow_mul',pow_two] at d4
    have hm := Nat.mod_eq_zero_of_dvd d4
    rw [Nat.add_mod,Nat.mul_mod] at hm
    have bound := Nat.mod_lt (b^k) (by decide : 0<4)
    interval_cases b^k%4 <;> omega
  have po := period hp hd dv
  have kp := hp.factorization_pos_of_dvd hd.ne' pd
  obtain ⟨k,kk⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
  let s := p^k*ordCompl[p] d
  have hrs : s*p=d := by
    have eq := Nat.ordProj_mul_ordCompl_eq_self d p
    change p^(d.factorization p)*ordCompl[p] d=d at eq
    calc s*p = p^(d.factorization p)*ordCompl[p] d := by
           dsimp only [s]
           conv_rhs => lhs; rw [kk,pow_succ]
           ring
         _ = d := eq
  have sp := Nat.pos_of_dvd_of_pos (show s∣d from hrs ▸ dvd_mul_right ..) hd
  let : Fact p.Prime := ⟨hp⟩
  have ps : p∣b^s-1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0<b))]
    push_cast
    exact sub_eq_zero.mpr (orderOf_dvd_iff_pow_eq_one.mp (po ▸ dvd_mul_left ..))
  have pb : ¬p∣b := fun h => base_ne_zero hp hd dv ((ZMod.natCast_eq_zero_iff _ _).mpr h)
  have bs := one_lt_pow₀ (show 1<b by omega) sp.ne'
  have bd := one_lt_pow₀ (show 1<b by omega) hd.ne'
  have lte := padicValNat.pow_sub_pow (hp.odd_of_ne_two two) bs ps (fun h => pb (hp.dvd_of_dvd_pow h)) hp.ne_zero
  simp only [one_pow,←pow_mul,hrs,padicValNat.self hp.one_lt] at lte
  have divides := divides_step (by omega : 1<b) sp hp
  rw [hrs] at divides
  have sn : b^s-1≠0 := by omega
  have dn : b^d-1≠0 := by omega
  have le := (Nat.factorization_le_iff_dvd (mul_ne_zero sn vn) dn).mpr divides p
  rw [Nat.factorization_mul sn vn,Finsupp.add_apply,Nat.factorization_def _ hp,Nat.factorization_def (b^d-1) hp] at le
  omega

/-- A Bang–Zsigmondy case for arbitrary base at least four. No squarefreeness assumption. -/
theorem primitive {b d : ℕ} (hb : 4≤b) (hd : 0<d) (four : 4∣d) :
    ∃ p : ℕ, p.Prime ∧ p∣value b d ∧ orderOf (b:ZMod p)=d := by
  have big := Nat.le_of_dvd hd four
  have gt := sub_one_lt_natAbs_cyclotomic_eval (n:=d) (q:=b) (by omega) (by omega)
  change b-1<value b d at gt
  by_contra! no
  have divides {p : ℕ} (hp : p.Prime) (pv : p∣value b d) : p∣d := by
    by_contra nd
    exact no p hp pv ((period hp hd pv).trans ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hp).mpr (Or.inr nd)))
  obtain ⟨p,hp,pv⟩ := Nat.exists_prime_and_dvd (by omega : value b d≠1)
  have pd := divides hp pv
  have only {s : ℕ} (hs : s.Prime) (sv : s∣value b d) : s=p := by
    by_contra ne
    have := largest hp hd pv hs (divides hs sv) ne
    have := largest hs hd sv hp pd (Ne.symm ne)
    omega
  have vd : value b d∣p := by
    apply (Nat.factorization_le_iff_dvd (by omega) hp.ne_zero).mp
    intro q
    by_cases h : q∈(value b d).primeFactors
    · obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp h
      obtain rfl := only qp qd
      rw [hp.factorization_self]
      exact first_power hb hp hd four pd pv
    · rw [←Nat.support_factorization] at h
      rw [Finsupp.notMem_support_iff.mp h]
      exact Nat.zero_le _
  have tot := Nat.le_of_dvd (Nat.totient_pos.mpr hd) (Nat.totient_dvd_of_dvd pd)
  rw [Nat.totient_prime hp] at tot
  have power := Nat.pow_le_pow_right (by omega : 0<b-1) tot
  have small : p≤(b-1)^(p-1) := by
    have h := Nat.lt_two_pow_self (n:=p-1)
    have e := Nat.pow_le_pow_left (by omega : 2≤b-1) (p-1)
    have := hp.two_le
    omega
  have bound := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n:=d) (q:=b) (by omega) (by omega)
  change (b-1)^d.totient<value b d at bound
  exact (Nat.not_le_of_lt (small.trans_lt (power.trans_lt bound))) (Nat.le_of_dvd hp.pos vd)

#print axioms primitive
end MultiRepeat
