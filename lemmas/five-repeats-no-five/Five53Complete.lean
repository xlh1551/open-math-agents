import Five53Leaf0
import Five53Universal
import FiveOddComplete
namespace FiveNoFive
theorem second_supplier_is_373 {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (e11 : n.factorization 11=2) :
    S={11,17,19,53,79} ∧ 373∣n ∧ ∀q∈ordinary n S, 11∣q+1 ↔ q=43 ∨ q=373 := by
  rcases D.shape with h41|h53
  · exact (excluded_41_exponent_two D h41 big h13 e11).elim
  have dv : 373∣n := by
    by_contra no
    exact seniorClose0 D h53 big h13 e11 no (second_cover D (h53.trans (by decide)) big h13 e11 no)
  refine ⟨h53,dv,fun q qm => ⟨fixed_supplier D big h13 e11 dv q qm,?_⟩⟩
  rintro (rfl|rfl) <;> decide
end FiveNoFive
#print axioms FiveNoFive.second_supplier_is_373
