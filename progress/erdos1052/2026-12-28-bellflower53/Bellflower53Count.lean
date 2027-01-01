import Bellflower53Pair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s k l a b : ℕ} {S : Finset ℕ}

/-- The indices of the positive prime powers dividing the odd part at one base. -/
noncomputable def bflPowers (n s : ℕ) : Finset (Σ _s : ℕ, ℕ) :=
  ((bgnOdd n s).primeFactors.sigma fun k => range ((bgnOdd n s).factorization k)).image
    (fun z => axpPair n s (z.1^(z.2+1)))

theorem bfl_pair_inj (same : axpPair n s a = axpPair n s b) : a = b := by
  have eq : (⟨s,a⟩ : Σ _s : ℕ, ℕ) = ⟨s,b⟩ := atb_inj n same
  exact congrArg (fun z : Σ _s : ℕ, ℕ => z.2) eq

#print axioms bfl_pair_inj

theorem bfl_powers_card (n s : ℕ) : (bflPowers n s).card = bgnMass (bgnOdd n s) := by
  let Z := (bgnOdd n s).primeFactors.sigma fun k => range ((bgnOdd n s).factorization k)
  calc
    (bflPowers n s).card = Z.card := by
      change (Z.image (fun z => axpPair n s (z.1^(z.2+1)))).card = Z.card
      apply card_image_of_injOn
      rintro ⟨k,i⟩ hi ⟨l,j⟩ hj same
      have pk := Nat.prime_of_mem_primeFactors (mem_sigma.mp hi).1
      have pl := Nat.prime_of_mem_primeFactors (mem_sigma.mp hj).1
      obtain ⟨rfl,rfl⟩ := bgn_inj pk pl (bfl_pair_inj same)
      rfl
    _ = bgnMass (bgnOdd n s) := by simp only [Z,card_sigma,card_range,bgnMass]

#print axioms bfl_powers_card

theorem bfl_powers_subset (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) (few : (antOther n S).card ≤ 4) :
    bflPowers n s ⊆ antOther n S := by
  have mass : bgnMass (bgnOdd n s) ≤ 4 :=
    ((single_le_sum (f := fun t => bgnMass (bgnOdd n t))
      (fun _ _ => Nat.zero_le _) sm).trans (bgn_mass D large cost at60 few)).trans few
  intro index hm
  unfold bflPowers at hm
  obtain ⟨⟨k,i⟩,zm,rfl⟩ := mem_image.mp hm
  obtain ⟨km,im⟩ := mem_sigma.mp zm
  have degree : i < (bgnOdd n s).factorization k := mem_range.mp im
  have pk := Nat.prime_of_mem_primeFactors km
  have cap : (bgnOdd n s).factorization k ≤ 4 :=
    (single_le_sum (f := fun q => (bgnOdd n s).factorization q)
      (fun _ _ => Nat.zero_le _) km).trans mass
  exact axj_power D large cost at60 sm pk
    ((pk.pow_dvd_iff_le_factorization (bgn_nonzero D sm)).mpr degree) (by change i < 5; omega)

#print axioms bfl_powers_subset

/-- A product of two distinct primes is absent from the prime-power image. -/
theorem bfl_semiprime_notMem (pk : k.Prime) (pl : l.Prime) (ne : k ≠ l) :
    axpPair n s (k*l) ∉ bflPowers n s := by
  unfold bflPowers
  intro hm
  obtain ⟨⟨q,i⟩,zm,same⟩ := mem_image.mp hm
  have pq := Nat.prime_of_mem_primeFactors (mem_sigma.mp zm).1
  have power : q^(i+1) = k*l := bfl_pair_inj same
  have dk : k ∣ q^(i+1) := by
    rw [power]
    exact ⟨l,rfl⟩
  have dl : l ∣ q^(i+1) := by
    rw [power]
    exact ⟨k,Nat.mul_comm k l⟩
  exact ne ((Nat.prime_eq_prime_of_dvd_pow pk pq dk).trans
    (Nat.prime_eq_prime_of_dvd_pow pl pq dl).symm)

#print axioms bfl_semiprime_notMem

theorem bfl_mass_add_one (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) (few : (antOther n S).card ≤ 4)
    (pk : k.Prime) (pl : l.Prime) (ne : k ≠ l)
    (hm : axpPair n s (k*l) ∈ antOther n S) :
    bgnMass (bgnOdd n s) + 1 ≤ (antOther n S).card := by
  have subset : insert (axpPair n s (k*l)) (bflPowers n s) ⊆ antOther n S := by
    intro z zm
    rcases mem_insert.mp zm with rfl | zm
    · exact hm
    · exact bfl_powers_subset D large cost at60 sm few zm
  calc
    bgnMass (bgnOdd n s) + 1 = (insert (axpPair n s (k*l)) (bflPowers n s)).card := by
      rw [card_insert_of_notMem (bfl_semiprime_notMem pk pl ne), bfl_powers_card]
    _ ≤ _ := card_le_card subset

#print axioms bfl_mass_add_one

theorem bfl_mass_add_two (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) (few : (antOther n S).card ≤ 4)
    (pk : k.Prime) (pl : l.Prime) (ne : k ≠ l)
    (hm : axpPair n s (k*l) ∈ antOther n S)
    (pa : a.Prime) (pb : b.Prime) (ne' : a ≠ b)
    (hm' : axpPair n s (a*b) ∈ antOther n S) (distinct : k*l ≠ a*b) :
    bgnMass (bgnOdd n s) + 2 ≤ (antOther n S).card := by
  let first := insert (axpPair n s (k*l)) (bflPowers n s)
  have miss : axpPair n s (a*b) ∉ first := by
    intro hm''
    rcases mem_insert.mp hm'' with eq | hp
    · exact distinct (bfl_pair_inj eq.symm)
    · exact bfl_semiprime_notMem pa pb ne' hp
  have subset : insert (axpPair n s (a*b)) first ⊆ antOther n S := by
    intro z zm
    rcases mem_insert.mp zm with rfl | zm
    · exact hm'
    rcases mem_insert.mp zm with rfl | zm
    · exact hm
    · exact bfl_powers_subset D large cost at60 sm few zm
  calc
    bgnMass (bgnOdd n s) + 2 = (insert (axpPair n s (a*b)) first).card := by
      rw [card_insert_of_notMem miss]
      dsimp only [first]
      rw [card_insert_of_notMem (bfl_semiprime_notMem pk pl ne), bfl_powers_card]
    _ ≤ _ := card_le_card subset

#print axioms bfl_mass_add_two

end FiveSeedForest
