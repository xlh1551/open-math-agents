import MersenneOddCyclotomicPrimes
import Mathlib.NumberTheory.ArithmeticFunction.Misc
open Polynomial
namespace MersenneOddPeriods

private theorem size_exceeds_prime {p d : ℕ} (hp : p.Prime) (odd : Odd d) (pd : p∣d) (large : 5≤p) :
    p<value d := by
  have grow (s : ℕ) (hs : 5≤s) : 8*s < 3*2^(s-1) := by
    induction s,hs using Nat.le_induction with
    | base => decide
    | succ s hs ih =>
      rw [show s+1-1=(s-1)+1 by omega,pow_succ]
      omega
  have dp : 0<d := by have := Nat.odd_iff.mp odd; omega
  have t := Nat.le_of_dvd (Nat.totient_pos.mpr dp) (Nat.totient_dvd_of_dvd pd)
  rw [Nat.totient_prime hp] at t
  have z := Nat.pow_le_pow_right (by decide : 0<2) t
  have bound := size_bound odd
  have gp := grow p large
  omega

/-- The odd-index base-two case of the classical Bang–Zsigmondy theorem. -/
theorem primitive_at_odd_index {d : ℕ} (odd : Odd d) (large : 1<d) :
    ∃ p : ℕ, p.Prime ∧ p∣value d ∧ orderOf (2:ZMod p)=d := by
  have vbig : 1<value d := sub_one_lt_natAbs_cyclotomic_eval (n:=d) (q:=2) large (by decide)
  have dn : d≠0 := by omega
  by_contra! no
  have divides {p : ℕ} (hp : p.Prime) (pv : p∣value d) : p∣d := by
    by_contra nd
    exact no p hp pv ((period_at_factor hp (by omega) pv).trans ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hp).mpr (Or.inr nd)))
  obtain ⟨p,hp,pv⟩ := Nat.exists_prime_and_dvd (by omega : value d≠1)
  have pd := divides hp pv
  have only {s : ℕ} (hs : s.Prime) (sv : s∣value d) : s=p := by
    by_contra ne
    have a := largest_if_imprimitive hp odd pv hs (divides hs sv) ne
    have b := largest_if_imprimitive hs odd sv hp pd (Ne.symm ne)
    omega
  have vd : value d∣p := by
    apply (Nat.factorization_le_iff_dvd (by omega) hp.ne_zero).mp
    intro q
    by_cases qpos : 0<(value d).factorization q
    · have mem : q∈(value d).primeFactors := by
        rw [←Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr qpos.ne'
      obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mem
      obtain rfl := only qp qd
      rw [hp.factorization_self]
      exact first_power hp odd pd pv
    · exact (Nat.eq_zero_of_not_pos qpos) ▸ Nat.zero_le _
  have p2 : p≠2 := fun eq => odd.not_two_dvd_nat (eq ▸ pd)
  have p3 : p≠3 := by
    rintro rfl
    have ord := period_at_factor hp (by omega) pv
    have od := odd.of_dvd_nat (Nat.ordCompl_dvd d 3)
    have one := pow_orderOf_eq_one (2:ZMod 3)
    rw [ord,show (2:ZMod 3)=-1 by decide,od.neg_pow,one_pow] at one
    exact (by decide : (-1:ZMod 3)≠1) one
  have high : 5≤p := by have := hp.two_le; have := Nat.odd_iff.mp (hp.odd_of_ne_two p2); omega
  exact (Nat.not_le_of_lt (size_exceeds_prime hp odd pd high)) (Nat.le_of_dvd hp.pos vd)

/-- Distinct nontrivial divisors of an odd r give distinct primes in 2^r−1. -/
theorem count_divisors {r : ℕ} (odd : Odd r) :
    r.divisors.card-1 ≤ (2^r-1).primeFactors.card := by
  classical
  let A := r.divisors.erase 1
  have rp : 0<r := by have := Nat.odd_iff.mp odd; omega
  have pick (d : ℕ) (hm : d∈A) : ∃ p∈(2^r-1).primeFactors, orderOf (2:ZMod p)=d := by
    obtain ⟨ne,md⟩ := Finset.mem_erase.mp hm
    have dd := Nat.dvd_of_mem_divisors md
    have pos := Nat.pos_of_mem_divisors md
    obtain ⟨p,hp,_,ord⟩ := primitive_at_odd_index (odd.of_dvd_nat dd) (by omega)
    have poweq : (2:ZMod p)^r=1 := orderOf_dvd_iff_pow_eq_one.mp (ord ▸ dd)
    have vd : p∣2^r-1 := by
      rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.two_pow_pos r)]
      push_cast
      exact sub_eq_zero.mpr poweq
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,vd,by have := one_lt_pow₀ (by decide : 1<2) rp.ne'; omega⟩,ord⟩
  let f (d : ℕ) := if h : d∈A then (pick d h).choose else 0
  have spec (d : ℕ) (mem : d∈A) : f d∈(2^r-1).primeFactors ∧ orderOf (2:ZMod (f d))=d := by
    rw [show f d=(pick d mem).choose from dif_pos mem]
    exact (pick d mem).choose_spec
  have sz : A.card ≤ (2^r-1).primeFactors.card := by
    apply Finset.card_le_card_of_injOn f (fun d h => (spec d h).1)
    intro a ha b hb eq
    have h := (spec a ha).2
    rw [eq,(spec b hb).2] at h
    exact h.symm
  simpa [A,Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd r,rp.ne'⟩)] using sz

/-- The number of divisors of r raises the lower bound on the exponent of five. -/
theorem divisor_five_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime) :
    let r := (padicValNat 2 n).factorization 2
    2^(r.divisors.card-1) ≤ n.factorization 5 := by
  have nt := (EvenFiveCompanion.prime_index_filter h hs four fp).1
  have odd : Odd ((padicValNat 2 n).factorization 2) := Nat.odd_iff.mpr (by omega)
  exact (Nat.pow_le_pow_right (by decide : 0<2) (count_divisors odd)).trans (FermatSquarefree.prime_core_budget h hs four fp)

/-- A bound requiring only the number of distinct prime factors of the index. -/
theorem distinct_five_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime) :
    let r := (padicValNat 2 n).factorization 2
    2^(2^r.primeFactors.card-1) ≤ n.factorization 5 := by
  let r := (padicValNat 2 n).factorization 2
  have nt := (EvenFiveCompanion.prime_index_filter h hs four fp).1
  change ¬2∣r at nt
  have nz : r≠0 := by rintro z; simp [z] at nt
  have card : 2^r.primeFactors.card ≤ r.divisors.card := by
    rw [Nat.card_divisors nz]
    calc 2^r.primeFactors.card = ∏ _p∈r.primeFactors,(2:ℕ) := by simp
         _ ≤ _ := Finset.prod_le_prod' (fun p h => by
           have z := (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors h)
           omega)
  exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le_sub_right card 1)).trans (divisor_five_budget h hs four fp)

#print axioms distinct_five_budget
#print axioms primitive_at_odd_index
#print axioms count_divisors
#print axioms divisor_five_budget
end MersenneOddPeriods
