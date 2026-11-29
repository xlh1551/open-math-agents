import FiveNoFiveExceptionalBillion
import FiveNoFiveMixedBillion
namespace FiveNoFive
open Finset

theorem five_billion_of_73453 {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (hit : 73453∣1+11^n.factorization 11) :
    5≤(large (ordinary n S) billionThreshold).card :=
  five_billion_with_eleven D h13 (eleven_billion_of_73453 D big h13 hit)

theorem six_mixed_of_eleven {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n)
    (condition : 4∣n.factorization 11 ∨ 73453∣1+11^n.factorization 11) :
    6≤(large (ordinary n S) 2500000).card := by
  have sz : S.card=5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  have roots (z : ℕ) (zm : z∈S) : (aboveBillion n S z).Nonempty := by
    by_cases eq : z=11
    · subst z
      exact condition.elim (eleven_billion_of_four D h13) (eleven_billion_of_73453 D big h13)
    · exact billion_source_except_eleven D h13 zm eq
  have h := mixed_billion_source_count D big (Subset.rfl) roots
  simpa only [sz] using h
end FiveNoFive
#print axioms FiveNoFive.five_billion_of_73453
#print axioms FiveNoFive.six_mixed_of_eleven
