import UnitaryFixedInjective
namespace UnitaryFixedSupport

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def simplePrimes (n z : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun r => ¬r∈({z}:Finset ℕ))

private theorem cleared {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (zl : 5≤z)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) :
    (2^n.factorization 2+1)*(z^n.factorization z+1)*(∏ p∈simplePrimes n z,(p+1))=
    2*(2^n.factorization 2*z^n.factorization z)*(∏ p∈simplePrimes n z,p) := by
  obtain ⟨div,simple⟩ := simple_of_unique_repeated h.2.ne' hs
  have zp := ((hs z).mpr rfl).1
  have src := (kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨zp,div,h.2.ne'⟩) (by omega) simple).2
  simpa only [simplePrimes,pow_succ,Nat.add_comm 1,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using src

/-- A unitary perfect number with just one repeated odd prime z≥5 is
uniquely determined by z and the set of prime divisors of the number.
The arithmetic argument is due to @Masselorc, project note 211809. -/
theorem unique_at_fixed_support {n v z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hv : Erdos1052.IsUnitaryPerfect v) (zl : 5≤z)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (ht : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣v ↔ p=z)
    (support : n.primeFactors=v.primeFactors) : n=v := by
  have zp := ((hs z).mpr rfl).1
  have zo := zp.odd_of_ne_two (by omega)
  have ap := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
  have bp := Nat.prime_two.factorization_pos_of_dvd hv.2.ne' (two_dvd_of_isUnitaryPerfect hv)
  let a := n.factorization 2
  let b := v.factorization 2
  let e := n.factorization z
  let f := v.factorization z
  let S := simplePrimes n z
  let X := ∏ p∈S,(p+1)
  let Y := ∏ p∈S,p
  have seq : simplePrimes v z=S := by simp only [S,simplePrimes,support]
  have h1 : (2^a+1)*(z^e+1)*X=2*(2^a*z^e)*Y := cleared hn zl hs
  have h2 := cleared hv zl ht
  rw [seq] at h2
  change (2^b+1)*(z^f+1)*X=2*(2^b*z^f)*Y at h2
  have pos : 0<X := Finset.prod_pos (fun p _ => by omega)
  have cm : coreRatio z a e=coreRatio z b f := by
    apply (cross_product (by omega)).mpr
    apply Nat.eq_of_mul_eq_mul_left pos
    calc
      _ = ((2^a+1)*(z^e+1)*X)*(2^b*z^f) := by ring
      _ = ((2^b+1)*(z^f+1)*X)*(2^a*z^e) := by rw [h1,h2];ring
      _ = _ := by ring
  obtain ⟨ab,ef⟩ := injective_core zl zo ap bp cm
  obtain ⟨_,simpleN⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨_,simpleV⟩ := simple_of_unique_repeated hv.2.ne' ht
  apply Nat.eq_of_factorization_eq hn.2.ne' hv.2.ne'
  intro p
  by_cases at2 : p=2
  · exact at2 ▸ ab
  by_cases atz : p=z
  · exact atz ▸ ef
  by_cases mem : p∈n.primeFactors
  · exact (simpleN p mem at2 atz).trans (simpleV p (support ▸ mem) at2 atz).symm
  have absent : p∉v.primeFactors := support ▸ mem
  have zer {u : ℕ} (no : p∉u.primeFactors) : u.factorization p=0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa using no
  rw [zer mem,zer absent]

end UnitaryFixedSupport
