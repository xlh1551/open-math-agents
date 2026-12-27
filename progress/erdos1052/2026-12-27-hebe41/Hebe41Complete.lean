import Hebe41Child

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n s t p q r : ℕ} {S : Finset ℕ}

theorem hbe_parent (D : Data n S) (pm : p ∈ crdOutside n S) (qm : q ∈ crdOutside n S)
    (rm : r ∈ eucBig n S 20) (first : r ∣ crdPower n p+1) (second : r ∣ crdPower n q+1) :
    p = q := by
  obtain ⟨ro, out⟩ := mem_sdiff.mp (mem_filter.mp rm).1
  have pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp ro).1
  have two : r ≠ 2 := fun e => (mem_sdiff.mp ro).2 (mem_insert.mpr (Or.inl e))
  by_contra ne
  exact separated D (mem_sdiff.mp pm).1 (mem_sdiff.mp qm).1 ne pr two out
    (by rw [Nat.add_comm 1, ←crdPower]; exact first)
    (by rw [Nat.add_comm 1, ←crdPower]; exact second)

/-- Direct factors have repeated parents. Children have ordinary parents
which themselves have a unique repeated parent. -/
theorem hbe_unique (D : Data n S) (sm : s ∈ S) (tm : t ∈ S)
    (left : r ∈ hbeBand n S s) (right : r ∈ hbeBand n S t) : s = t := by
  obtain ⟨rm, l⟩ := mem_filter.mp left
  obtain ⟨_, h⟩ := mem_filter.mp right
  have so := crd_cover D sm
  have to' := crd_cover D tm
  have base (p : ℕ) (m : p ∈ eucBig n S 20) := mem_sdiff.mp (mem_filter.mp m).1
  rcases l with rs|⟨p, pm, ps, rp⟩ <;> rcases h with rt|⟨q, qm, qt, rq⟩
  · exact hbe_parent D so to' rm rs rt
  · have eq := hbe_parent D so (base q qm).1 rm rs rq
    exact ((base q qm).2 (eq ▸ sm)).elim
  · have eq := hbe_parent D (base p pm).1 to' rm rp rt
    exact ((base p pm).2 (eq.symm ▸ tm)).elim
  have eq := hbe_parent D (base p pm).1 (base q qm).1 rm rp rq
  exact hbe_parent D so to' pm ps (eq.symm ▸ qt)

/-- On support 41 with odd cost at most thirteen, the five repeated
bases supply at least ten large ordinary primes outside the binary forest. -/
theorem hbe_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) (cost : oddCost S (sourceForest n S 2) ≤ 13) :
    10 ≤ (eucBig n S 20).card := by
  have dis : Set.PairwiseDisjoint (↑S) (hbeBand n S) := by
    intro s sm t tm ne
    exact disjoint_left.mpr fun _ l r => ne (hbe_unique D sm tm l r)
  have sub : S.biUnion (hbeBand n S) ⊆ eucBig n S 20 := by
    intro r rm
    obtain ⟨s, _, hit⟩ := mem_biUnion.mp rm
    exact (mem_filter.mp hit).1
  have le := card_le_card sub
  rw [card_biUnion dis] at le
  have lb : (∑ _s ∈ S, (2:ℕ)) ≤ (eucBig n S 20).card :=
    (sum_le_sum fun _ sm => hbe_two D large shape cost sm).trans le
  rw [sum_const, show S.card = 5 by rw [shape]; decide] at lb
  exact lb

#print axioms hbe_parent
#print axioms hbe_unique
#print axioms hbe_complete

end FiveSeedForest
