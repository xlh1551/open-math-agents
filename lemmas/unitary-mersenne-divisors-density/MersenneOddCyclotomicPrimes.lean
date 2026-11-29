import MersenneOddCyclotomicSize
import Mathlib.NumberTheory.Multiplicity
open Polynomial
namespace MersenneOddPeriods

private theorem mersenne_dvd_iff {p s : ℕ} : p∣2^s-1 ↔ (2:ZMod p)^s=1 := by
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.two_pow_pos s)]
  push_cast
  exact sub_eq_zero

theorem period_at_factor {p d : ℕ} (hp : p.Prime) (hd : 0<d) (dv : p∣value d) :
    orderOf (2:ZMod p) = ordCompl[p] d := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero ((ordCompl[p] d : ℕ):ZMod p) := ⟨fun h => Nat.not_dvd_ordCompl hp hd.ne' ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have root : (cyclotomic d (ZMod p)).IsRoot (2:ZMod p) := by
    simpa only [map_cyclotomic_int,Nat.cast_ofNat] using OddFiveSeeds.root_of_eval_prime (b:=2) (cyclotomic d ℤ) dv
  have factor := Nat.ordProj_mul_ordCompl_eq_self d p
  change p^(d.factorization p)*ordCompl[p] d=d at factor
  rw [←factor] at root
  exact (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp root).eq_orderOf.symm

theorem largest_if_imprimitive {p d : ℕ} (hp : p.Prime) (odd : Odd d) (dv : p∣value d)
    {s : ℕ} (hs : s.Prime) (sd : s∣d) (ne : s≠p) : s<p := by
  have dpos : 0<d := by have := Nat.odd_iff.mp odd; omega
  have po := period_at_factor hp dpos dv
  have compl := Nat.ordCompl_dvd d p
  have oo := odd.of_dvd_nat compl
  have pc : 0<ordCompl[p] d := Nat.pos_of_dvd_of_pos compl dpos
  have pm : p∣2^(ordCompl[p] d)-1 := mersenne_dvd_iff.mpr ((po ▸ pow_orderOf_eq_one (2:ZMod p)))
  have p2 : p≠2 := by
    rintro rfl
    have z := dvd_pow_self 2 pc.ne'
    have up := Nat.two_pow_pos (ordCompl[2] d)
    omega
  let : Fact p.Prime := ⟨hp⟩
  have nz : (2:ZMod p)≠0 := fun e => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)))
  have cp : s∣ordCompl[p] d := Nat.dvd_ordCompl_of_dvd_not_dvd sd (fun z => ne ((Nat.prime_dvd_prime_iff_eq hp hs).mp z).symm)
  have divides := ZMod.orderOf_dvd_card_sub_one nz
  rw [po] at divides
  have := Nat.le_of_dvd (show 0<p-1 by have := hp.two_le; omega) (cp.trans divides)
  omega

private theorem step_dvd {s p : ℕ} (hs : 0<s) (hp : p.Prime) :
    (2^s-1)*value (s*p) ∣ 2^(s*p)-1 := by
  have mem : s∈(s*p).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,by
    nlinarith only [hp.two_le,hs,Nat.mul_le_mul_left s hp.two_le]⟩
  have ev := eval_dvd (x:=(2:ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ mem)
  simp only [eval_mul,eval_sub,eval_X,eval_pow,eval_one] at ev
  have cast1 (j:ℕ) : ((2:ℤ)^j-1).natAbs=2^j-1 := by
    have h : ((2^j-1:ℕ):ℤ)=(2:ℤ)^j-1 := by rw [Nat.cast_sub (Nat.two_pow_pos j)]; push_cast; rfl
    rw [←h,Int.natAbs_natCast]
  simpa only [Int.natAbs_mul,cast1,value] using Int.natAbs_dvd_natAbs.mpr ev

/-- A prime factor of the index can only occur once in its cyclotomic value. -/
theorem first_power {p d : ℕ} (hp : p.Prime) (odd : Odd d) (pd : p∣d) (dv : p∣value d) :
    (value d).factorization p ≤ 1 := by
  have pos : 0<d := by have := Nat.odd_iff.mp odd; omega
  have po := period_at_factor hp pos dv
  have kpos := hp.factorization_pos_of_dvd pos.ne' pd
  obtain ⟨k,kk⟩ := Nat.exists_eq_succ_of_ne_zero kpos.ne'
  let s := p^k*ordCompl[p] d
  have hrs : s*p = d := by
    have eq := Nat.ordProj_mul_ordCompl_eq_self d p
    change p^(d.factorization p)*ordCompl[p] d=d at eq
    calc s*p = p^(d.factorization p)*ordCompl[p] d := by
           dsimp only [s]
           conv_rhs => lhs; rw [kk,pow_succ]
           ring
         _ = d := eq
  have sp : 0<s := Nat.pos_of_dvd_of_pos (show s∣d from hrs ▸ dvd_mul_right ..) pos
  have od := odd.of_dvd_nat pd
  let : Fact p.Prime := ⟨hp⟩
  have ps : p∣2^s-1 := mersenne_dvd_iff.mpr (orderOf_dvd_iff_pow_eq_one.mp (po ▸ dvd_mul_left ..))
  have p2 : ¬p∣2 := fun h => od.not_two_dvd_nat (by
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h])
  have lte := padicValNat.pow_sub_pow od (show 1<2^s from one_lt_pow₀ (by decide) sp.ne')
    ps (fun hd => p2 (hp.dvd_of_dvd_pow hd)) hp.ne_zero
  simp only [one_pow,←pow_mul,hrs,padicValNat.self hp.one_lt] at lte
  have divides := step_dvd sp hp
  rw [hrs] at divides
  have sn : 2^s-1≠0 := by have := one_lt_pow₀ (by decide : 1<2) sp.ne'; omega
  have dn : 2^d-1≠0 := by have := one_lt_pow₀ (by decide : 1<2) pos.ne'; omega
  have vn : value d≠0 := by
    have gt := sub_one_lt_natAbs_cyclotomic_eval (n:=d) (q:=2) (show 1<d by have := Nat.le_of_dvd pos pd; have := hp.two_le; omega) (by decide)
    exact (lt_trans (by decide : 0<2-1) gt).ne'
  have le := (Nat.factorization_le_iff_dvd (mul_ne_zero sn vn) dn).mpr divides p
  rw [Nat.factorization_mul sn vn,Finsupp.add_apply,Nat.factorization_def _ hp,Nat.factorization_def (2^d-1) hp] at le
  omega

#print axioms first_power
#print axioms largest_if_imprimitive
end MersenneOddPeriods
