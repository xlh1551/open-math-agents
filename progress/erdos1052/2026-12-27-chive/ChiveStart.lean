import ChivePick

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

variable {g a b : Bool} {J : Finset ℕ} {t : ℕ}

theorem chi_last (D : Data n S)
    (hg : g = true ↔ 7 ∈ crdOutside n S)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17)
    (seven : g = true → 7 ∈ J)
    (plain : ∀ p ∈ crdOutside n S \ J, crdPower n p < 2^50 → p ∉ S) :
    ∀ p ∈ crdOutside n S \ J, chiLast g b < crdPower n p := by
  intro p h
  by_cases low : crdPower n p < 2^50
  · obtain ⟨pm, miss⟩ := mem_sdiff.mp h
    have ne : p ≠ 7 := by
      rintro rfl
      exact miss (seven (hg.mpr pm))
    obtain ⟨lo, hi⟩ := chc_floor D pm (plain p h low) ne
    by_cases hit : g = true
    · by_cases bad : b = true
      · rw [hit, bad]
        exact hi (Or.inr (hb.mp bad))
      have eq : b = false := by simpa using bad
      rw [hit, eq]
      exact lo
    have eq : g = false := by simpa using hit
    rw [eq]
    exact hi (Or.inl (fun mem => hit (hg.mpr mem)))
  have le : chiLast g b ≤ 30 := by cases g <;> cases b <;> decide
  omega

theorem chi_start (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 4)
    (shape : S = crlLabels t) (ht : t = 41 ∨ t = 53)
    (hg : g = true ↔ 7 ∈ crdOutside n S)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    ¬ chiTest t (aubOdd S T) m g a b (chiPick n 11) (chiPick n 17) := by
  intro T m ok
  let L := chiEntries g a b (chiPick n 11) (chiPick n 17)
  let xs := L.map Prod.fst
  let v := (L.map fun z => z.2.2).sum
  have off : chiOff a b ≤ 4 := by cases a <;> cases b <;> decide
  have m11 : 11 ∈ crdOutside n S := crd_cover D
    (by rcases D.shape with h|h <;> rw [h] <;> decide)
  have m17 : 17 ∈ crdOutside n S := crd_cover D
    (by rcases D.shape with h|h <;> rw [h] <;> decide)
  obtain ⟨sub, small, pay, shift, prod⟩ := chi_rows L chi_nodup (chi_entries D hg ha hb)
  have first : a = true → crdPower n 11 < 2^50 → 11 ∈ xs.toFinset :=
    fun _ low => chi_eleven (chi_nonzero m11 low)
  have second : b = true → crdPower n 17 < 2^50 → 17 ∈ xs.toFinset :=
    fun _ low => chi_seventeen (chi_nonzero m17 low)
  obtain ⟨many, plain⟩ := chc_complete D cost ha hb small first second
  have last := chi_last D hg hb (fun hit => chi_seven hit) plain
  have slots : v+10 ≤ m+chiOff a b := (chi_prefix D cost off many plain sub pay).1
  have live := chi_sound D cost shape ht 12 (xs:=xs) off many plain sub pay last
  dsimp only at live
  unfold xs at live
  rw [shift, prod] at live
  exact live (ok slots)

#print axioms chi_last
#print axioms chi_start

end FiveSeedForest
