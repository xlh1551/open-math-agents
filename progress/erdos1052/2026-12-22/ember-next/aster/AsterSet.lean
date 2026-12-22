import AsterBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def asterGaps (G : Finset ℕ) := G.filter fun g => 3≤g ∧ Odd g

noncomputable def asterSet (E N : ℕ) (G : Finset ℕ) : Finset ℕ :=
  (Ico E (E+N)).filter fun e => ∃ g∈G,AsterAt e g

noncomputable def asterSum (G : Finset ℕ) : ℚ :=
  ∑ g∈asterGaps G,aniseSigma (zephyrOmit g)^2

theorem aster_nz {G : Finset ℕ} (hg : g∈asterGaps G) : zephyrOmit g≠0 := by
  obtain ⟨_,_,odd⟩ := mem_filter.mp hg
  have := Nat.odd_iff.mp odd
  unfold zephyrOmit
  omega

theorem aster_cover (E N M : ℕ) (G : Finset ℕ) {V : Finset ℕ}
    (inside : V ⊆ Ico E (E+N)) (qual : ∀e∈V,M≤e → ∃g∈G,AsterAt e g) :
    V.card ≤ M+∑ g∈asterGaps G,(asterSlice E N M g).card := by
  have sub : V ⊆ range M ∪ (asterGaps G).biUnion (asterSlice E N M) := by
    intro e he
    have mem := inside he
    by_cases lt : e<M
    · exact mem_union_left _ (mem_range.mpr lt)
    obtain ⟨g,hg,hit⟩ := qual e he (le_of_not_gt lt)
    obtain ⟨gp,odd,_⟩ := aster_gap hit
    exact mem_union_right _ (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,gp,odd⟩,
      mem_filter.mpr ⟨mem,le_of_not_gt lt,hit⟩⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  exact Nat.add_le_add_left card_biUnion_le _

theorem aster_counted (E : ℕ) (G : Finset ℕ) (high : 252≤t) (low : 2^t≤N)
    {V : Finset ℕ} (inside : V ⊆ Ico E (E+N))
    (qual : ∀e∈V,9*((2^(t/9))^2)^4*t≤e → ∃g∈G,AsterAt e g) :
    (t:ℚ)^2*V.card ≤ N*(1+64*asterSum G) := by
  let X := (2^(t/9))^2
  let M := 9*X^4*t
  have start : (t:ℚ)^2*M ≤ N := by
    exact_mod_cast (aster_cutoff high rfl (rfl : X=(2^(t/9))^2) low).2.2.1
  have card : (V.card:ℚ) ≤ (M:ℚ)+↑(∑ g∈asterGaps G,(asterSlice E N M g).card) := by
    exact_mod_cast aster_cover E N M G inside qual
  apply (mul_le_mul_of_nonneg_left card (sq_nonneg _)).trans
  rw [mul_add,Nat.cast_sum,Finset.mul_sum]
  have h := sum_le_sum (s:=asterGaps G) (fun g hg =>
    aster_per_gap E high rfl (rfl : X=(2^(t/9))^2) low (aster_nz hg))
  apply (add_le_add start h).trans
  unfold asterSum
  rw [←Finset.mul_sum]
  exact le_of_eq (by ring)

theorem aster_arbitrary (E : ℕ) (G : Finset ℕ) (high : 252≤t) (low : 2^t≤N) :
    (t:ℚ)^2*(asterSet E N G).card ≤ N*(1+64*asterSum G) :=
  aster_counted E G high low (filter_subset _ _) (fun _ h _ => (mem_filter.mp h).2)

#print axioms aster_nz
#print axioms aster_cover
#print axioms aster_counted
#print axioms aster_arbitrary

end FiveSeedForest
