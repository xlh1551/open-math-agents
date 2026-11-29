import UnitaryPoolSound
import Mathlib.Data.Nat.GCD.BigOperators
namespace UnitaryPool
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- The finite checker applies to any odd prime-power component, with no
upper bound on its prime or exponent. -/
theorem value_of_checked_pool {n z : ℕ} {ps : List ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z∈n.primeFactors) (z2 : z≠2) (checked : survey ps 1 1=true)
    (remaining : ∀ p∈n.primeFactors, p≠2 → p≠z → p∈ps ∧ n.factorization p=1) :
    knownValue n=true := by
  let S := (n.primeFactors.erase 2).filter (fun r => ¬r∈({z}:Finset ℕ))
  let a := n.factorization 2
  let B := z^n.factorization z
  let X := ∏ p∈S,(p+1)
  let Y := ∏ p∈S,p
  have h2 := two_dvd_of_isUnitaryPerfect h
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,h.2.ne'⟩
  have zp := Nat.prime_of_mem_primeFactors hz
  have info {p : ℕ} (hp : p∈S) : p∈n.primeFactors ∧ p≠z ∧ p∈ps ∧ n.factorization p=1 := by
    obtain ⟨em,nz⟩ := Finset.mem_filter.mp hp
    have ne : p≠z := by simpa only [Finset.mem_singleton] using nz
    have original := Finset.mem_of_mem_erase em
    exact ⟨original,ne,remaining p original (Finset.ne_of_mem_erase em) ne⟩
  have sub : S⊆ps.toFinset := fun p mem => List.mem_toFinset.mpr (info mem).2.2.1
  have pair : testPair X Y=true := by simpa only [Nat.one_mul] using covered ps 1 1 checked S sub
  have balance := (kernel_balance_one h hz z2 (fun p m p2 pz => (remaining p m p2 pz).2)).2
  have bal : (2^a+1)*(B+1)*X=2*(2^a*B)*Y := by
    simpa only [a,B,X,Y,S,pow_succ,Nat.add_comm 1,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using balance
  have cop : B.Coprime Y := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (Nat.coprime_primes zp (Nat.prime_of_mem_primeFactors (info hp).1)).mpr (info hp).2.1.symm
  have yp : 0<Y := Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors (info hp).1).pos)
  have positive : 0<B := pow_pos zp.pos _
  have value := test_sound (show 0<X from Finset.prod_pos (fun _ _ => by omega)) yp
    (Nat.prime_two.factorization_pos_of_dvd h.2.ne' h2) positive (zp.odd_of_ne_two z2).pow cop bal pair
  have orig := prod_primeFactors_pow_self h.2.ne'
  rw [←Finset.mul_prod_erase _ _ two,
    ←Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun r => r∈({z}:Finset ℕ)),
    filter_mem_singleton hz z2,Finset.prod_singleton] at orig
  have small : (∏ p∈S,p^n.factorization p)=Y :=
    Finset.prod_congr rfl (fun p hp => by rw [(info hp).2.2.2,pow_one])
  change 2^a*(B*(∏ p∈S,p^n.factorization p))=n at orig
  rw [small,←Nat.mul_assoc] at orig
  rwa [←orig]

private theorem odd_prime_present {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∃ p∈n.primeFactors, p≠2 := by
  have btn := two_dvd_of_isUnitaryPerfect h
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,btn,h.2.ne'⟩
  by_contra! none
  have only : n.primeFactors=({2}:Finset ℕ) := by
    ext p;simp only [Finset.mem_singleton]
    exact ⟨fun pm => none p pm,fun eq => eq ▸ two⟩
  have self := prod_primeFactors_pow_self h.2.ne'
  have prod := prod_eq_two_mul h
  rw [only,Finset.prod_singleton] at self prod
  have pos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' btn
  have high := one_lt_pow₀ (by decide : 1<(2:ℕ)) pos.ne'
  omega

theorem value_with_at_most_one_exception {n : ℕ} {ps : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (checked : survey ps 1 1=true)
    (one : ∃ z : ℕ, ∀ p∈n.primeFactors, p≠2 → p≠z → p∈ps ∧ n.factorization p=1) :
    knownValue n=true := by
  obtain ⟨z,rest⟩ := one
  by_cases ok : z∈n.primeFactors ∧ z≠2
  · exact value_of_checked_pool h ok.1 ok.2 checked rest
  obtain ⟨q,mem,q2⟩ := odd_prime_present h
  apply value_of_checked_pool h mem q2 checked
  intro p pm p2 _
  exact rest p pm p2 (fun eq => ok (eq ▸ And.intro pm p2))

end UnitaryPool
