import AuriniaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem aur_extract {a j : ℕ} {A : Finset ℕ} (spec : ∀ q∈A,q.Prime ∧ q≠2)
    (pos : 0<a) (div : a∣2^j*(∏ q∈A,q)) :
    ∃ k : ℕ,∃ J : Finset ℕ,J⊆A ∧ a=2^k*(∏ q∈J,q) := by
  induction A using Finset.induction_on generalizing a with
  | empty =>
    rw [prod_empty,mul_one] at div
    obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
    exact ⟨k,∅,Subset.rfl,by rw [prod_empty,mul_one,eq]⟩
  | @insert q A fresh ih =>
    have qp := (spec q (mem_insert_self ..)).1
    have rest : ∀ r∈A,r.Prime ∧ r≠2 := fun r rm => spec r (mem_insert_of_mem rm)
    rw [prod_insert fresh,mul_left_comm] at div
    by_cases hit : q∣a
    · obtain ⟨t,rfl⟩ := hit
      have tp : 0<t := Nat.pos_of_mul_pos_left pos
      obtain ⟨k,J,sub,eq⟩ := ih rest tp (Nat.dvd_of_mul_dvd_mul_left qp.pos div)
      refine ⟨k,insert q J,insert_subset_insert q sub,?_⟩
      rw [prod_insert (fun h => fresh (sub h)),eq,mul_left_comm]
    have co := (qp.coprime_iff_not_dvd.mpr hit).symm
    obtain ⟨k,J,sub,eq⟩ := ih rest pos (co.dvd_of_dvd_mul_left div)
    exact ⟨k,J,sub.trans (subset_insert _ _),eq⟩

theorem aur_power {q n a b : ℕ} (pos : 0<n) (lo : 2^b<q+1)
    (hi : q+1≤2^(b+1)) (eq : q+1=2^a*n) : a=Nat.log 2 (2^(b+1)/n) := by
  apply Eq.symm
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact (Nat.le_div_iff_mul_le pos).mpr (eq ▸ hi)
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [pow_succ',pow_succ',mul_assoc,←eq]
  exact Nat.mul_lt_mul_of_pos_left lo (by decide)

#print axioms aur_extract
#print axioms aur_power

end FiveSeedForest
