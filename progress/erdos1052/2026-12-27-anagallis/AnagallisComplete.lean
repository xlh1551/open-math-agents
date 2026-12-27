import AnagallisModulus
import AnagallisWeighted
import AnagallisPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem ang_mass {D : Finset (Finset ℕ)} {s : ℕ}
    (prime : ∀ A∈D,∀ p∈A,Nat.Prime p ∧ 3<p)
    (small : ∀ A∈D,(∏ p∈A,p) ≤ 2^s) :
    (∑ A∈D,∏ p∈A,((angRoots p).card:ℚ)/p) ≤ 9*(1+2*(s:ℚ)) := by
  let f := fun A : Finset ℕ => ∏ p∈A,p
  have pr (A : Finset ℕ) (ha : A∈D) (p : ℕ) (hp : p∈A) := (prime A ha p hp).1
  have inj : Set.InjOn f ↑D := by
    intro A ha C hc eq
    change (∏ p∈A,p)=(∏ p∈C,p) at eq
    have same := congrArg Nat.primeFactors eq
    rwa [Nat.primeFactors_prod (pr A ha),Nat.primeFactors_prod (pr C hc)] at same
  have sub : D.image f ⊆ angGood (2^s) := by
    intro d hd
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hd
    exact ang_admissible (prime A ha) (small A ha)
  calc
    _ = ∑ A∈D,angWeight (f A) := by
      apply sum_congr rfl
      intro A ha
      unfold angWeight f
      rw [ang_crt A (pr A ha),Nat.cast_prod,Nat.cast_prod,prod_div_distrib]
    _ = ∑ d∈D.image f,angWeight d := (sum_image inj).symm
    _ ≤ ∑ d∈angGood (2^s),angWeight d :=
      sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => by unfold angWeight; positivity)
    _ ≤ _ := ang_weighted s

#print axioms ang_mass

end FiveSeedForest
