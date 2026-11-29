import Five541Complete
import FiveNoFiveAllSuppliers
namespace FiveNoFive

theorem only_small_source_primes {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n)
    (mode : S={11,17,19,41,79} ∨ n.factorization 11=2)
    (qp : q.Prime) (small : q<12289) (hit : q∣sourceProduct n S) :
    q=3 ∨ q=43 ∨ (q=61 ∧ n.factorization 11=2) := by
  rcases small_source_product_prime D big h13 mode qp small hit with h|h|h|⟨rfl,shape⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact (no11923_of_41 D shape big h13 (hit.trans (source_product_dvd D))).elim
end FiveNoFive
#print axioms FiveNoFive.only_small_source_primes
