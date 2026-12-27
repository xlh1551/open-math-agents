import EvergreenProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n p q r k : ℕ} {S W : Finset ℕ}

theorem evg_simple (D : Data n S) (C : chrClosed n S W) (rm : r ∈ W)
    (qm : q ∈ W) : ¬q^2 ∣ r+1 := by
  intro sq
  obtain ⟨pn, ne, out⟩ := mem_filter.mp (mem_of_mem_erase (C.1 qm))
  have pr := Nat.prime_of_mem_primeFactors pn
  have ro := mem_of_mem_erase (C.1 rm)
  have dv : q^2 ∣ 2*n := by
    rw [←prod_eq_two_mul D.perfect]
    exact (arn_shifted_dvd D ro sq).trans
      (dvd_prod_of_mem (fun p => 1+p^n.factorization p) (mem_filter.mp ro).1)
  have cop := ((Nat.coprime_primes pr Nat.prime_two).mpr ne).pow_left 2
  have power := (pr.pow_dvd_iff_le_factorization D.perfect.2.ne').mp
    (cop.dvd_of_dvd_mul_left dv)
  rw [simple D pr ne (Nat.dvd_of_mem_primeFactors pn) out] at power
  omega

/-- With just one ordinary child the multiplier is smooth over the
repeated support and 2. The residue test cuts the short list to 28. -/
theorem evg_single (D : Data n S) (C : chrClosed n S W) (rm : r ∈ W)
    (qm : q ∈ ordinaryChildren W r)
    (only : ∀ p ∈ ordinaryChildren W r, p = q) :
    ∃ k : ℕ, r+1 = q*k ∧ k%6 = 2 ∧ k.primeFactors ⊆ insert 2 S := by
  obtain ⟨qw, ⟨k, eq⟩⟩ := mem_filter.mp qm
  have qr := (ced_spec D (C.1 qw)).2
  have rr := (ced_spec D (C.1 rm)).2
  have rem : k%6 = 2 := by
    have same := congrArg (fun z : ℕ => z%6) eq
    rw [Nat.add_mod, rr, Nat.mul_mod, qr, one_mul, Nat.mod_mod] at same
    exact same.symm
  refine ⟨k, eq, rem, ?_⟩
  intro p pm
  obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp pm
  by_contra miss
  obtain ⟨ne, out⟩ := not_or.mp (fun h => miss (mem_insert.mpr h))
  have hit : p ∣ r+1 := eq.symm ▸ dvd_mul_of_dvd_right dv q
  have pw := chr_child D C rm pr ne out hit
  have same := only p (mem_filter.mpr ⟨pw, hit⟩)
  subst p
  apply evg_simple D C rm qw
  rw [eq, sq]
  exact Nat.mul_dvd_mul_left _ dv

/-- Two ordinary children force the exact smallest parent or one at
least twice as large after adding one. -/
theorem evg_double (D : Data n S) (C : chrClosed n S W) (rm : r ∈ W)
    (qm : q ∈ ordinaryChildren W r) (pm : p ∈ ordinaryChildren W r) (ne : q ≠ p) :
    r+1 = 2*q*p ∨ 4*q*p ≤ r+1 := by
  obtain ⟨qw, qh⟩ := mem_filter.mp qm
  obtain ⟨pw, ph⟩ := mem_filter.mp pm
  obtain ⟨qp, qr⟩ := ced_spec D (C.1 qw)
  obtain ⟨pp, pr⟩ := ced_spec D (C.1 pw)
  have rr := (ced_spec D (C.1 rm)).2
  have odd := (Nat.odd_iff.mpr (by omega : q%2 = 1)).mul (Nat.odd_iff.mpr (by omega : p%2 = 1))
  have pair := ((Nat.coprime_primes qp pp).mpr ne).mul_dvd_of_dvd_of_dvd qh ph
  have both : 2*(q*p) ∣ r+1 :=
    (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd (by omega) pair
  obtain ⟨d, eq⟩ := both
  by_cases one : d = 1
  · exact Or.inl (by rw [eq, one, mul_one, mul_assoc])
  have pos : 0 < d := by
    by_contra! bad
    rw [show d = 0 by omega, mul_zero] at eq
    omega
  right
  rw [eq, show 4*q*p = 2*(q*p)*2 by ring]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms evg_simple
#print axioms evg_single
#print axioms evg_double

end FiveSeedForest
