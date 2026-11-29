import FiveUniqueBudget
import FiveUniqueMask
namespace FiveNoFive
open Finset

def oddExponentFloor (p : ℕ) := if p=11 then 6 else 8

theorem owns61_of_odd_half {n : ℕ} {S : Finset ℕ} (D : Data n S) (mode : n.factorization 11%4=2) :
    ∀p∈ordinary n S, 61∣p+1 → p=11 := by
  have one : 61∣1+11^n.factorization 11 := by
    let u := n.factorization 11/2
    have ou : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
    have eq : 2*u=n.factorization 11 := by dsimp [u];omega
    have dv := ou.nat_add_dvd_pow_add_pow (11^2:ℕ) 1
    rw [one_pow,←pow_mul,eq] at dv
    exact (by decide : 61∣11^2+1).trans (by simpa only [Nat.add_comm 1] using dv)
  have ms : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
  intro p pm div
  have ⟨mem,p2,np⟩ := mem_filter.mp pm
  have exp := simple D (Nat.prime_of_mem_primeFactors mem) p2 (Nat.dvd_of_mem_primeFactors mem) np
  by_contra ne
  exact separated D mem (mem_of_repeated D ms) ne (by norm_num1 : Nat.Prime 61) (by decide)
    (outside_actual D (by decide)) (by simpa only [exp,pow_one,Nat.add_comm 1] using div) one

theorem odd_exponents {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79}) (h13 : 13∣n)
    (mode : n.factorization 11%4=2) (ne2 : n.factorization 11≠2) :
    ∀p∈S,oddExponentFloor p≤n.factorization p := by
  intro p pm
  by_cases eq : p=11
  · subst p;change 6≤n.factorization 11;omega
  · simpa only [oddExponentFloor,minimumExponent,if_neg eq] using minimum_exponents D shape h13 p pm
end FiveNoFive
