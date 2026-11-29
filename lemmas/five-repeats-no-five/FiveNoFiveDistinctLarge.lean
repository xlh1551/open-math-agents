import FiveNoFiveSourceCounts
namespace FiveNoFive
open Finset

private theorem count_sources {n : ℕ} {S R : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (sub : R⊆S) (high : ∀p∈R,512∣n.factorization p) :
    1+R.card ≤ (large (ordinary n S) 131071).card := by
  have charge : R.card≤∑p∈R,(ordCompl[2] (n.factorization p)).divisors.card := by
    calc
      R.card = ∑_p∈R,1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p pm
        have pr := ((D.repeated p).mp (sub pm)).1
        have ep := pr.factorization_pos_of_dvd D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_repeated D (sub pm)))
        exact card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(Nat.ordCompl_pos 2 ep.ne').ne'⟩⟩
  exact (Nat.add_le_add (le_max_left 1 _) charge).trans (combined_source_budget D big h13 sub high)

theorem five_distinct_large {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 5≤(large (ordinary n S) 131071).card := by
  have h := count_sources D big h13 (R:=S.erase 11) (erase_subset ..)
    (fun p pm => repeat_multiple D h13 (mem_of_mem_erase pm) (Or.inl (mem_erase.mp pm).1))
  have size : (S.erase 11).card=4 := by rcases D.shape with h|h <;> rw [h] <;> decide
  simpa only [size] using h

theorem six_distinct_large {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (four : 4∣n.factorization 11) :
    6≤(large (ordinary n S) 131071).card := by
  have h := count_sources D big h13 (R:=S) (Subset.rfl) (fun p pm => repeat_multiple D h13 pm (Or.inr four))
  have size : S.card=5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  simpa only [size] using h

theorem residual_six_large {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (hit : 11923∣n) :
    6≤(large (ordinary n S) 131071).card :=
  six_distinct_large D big h13 (dvd_trans (by decide : 4∣2048) (residual11923 D big h13 hit).2)

end FiveNoFive
#print axioms FiveNoFive.five_distinct_large
#print axioms FiveNoFive.residual_six_large
