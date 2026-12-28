import Succisa53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

/-- A low search can remove 31 even when the original mask omits it.
The extra exclusion comes from the definition of the outside set. -/
def swxMasks (b : Bool) (M : List (List ℕ)) : List (List ℕ) :=
  if b then M.map (fun A => 31 :: A) else M

abbrev swxReady (b : Bool) (z : SliEntry) : Prop :=
  stxReady b (z.1, swxMasks b z.2)

def swxCheck (b : Bool) (z : SliEntry) : Bool :=
  stxCheck paePlain 3 b z.1 (swxMasks b z.2)

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

theorem swx_mask {A : List ℕ} {M : List (List ℕ)}
    (pick : A ∈ M) (dis : Disjoint A.toFinset (kdnOutside n S b)) :
    ∃ B ∈ swxMasks b M, Disjoint B.toFinset (kdnOutside n S b) := by
  cases b
  · exact ⟨A, pick, dis⟩
  change ∃ B ∈ M.map (fun U => 31 :: U), Disjoint B.toFinset (kdnOutside n S true)
  refine ⟨31 :: A, List.mem_map.mpr ⟨A, pick, rfl⟩, disjoint_left.mpr ?_⟩
  intro q qm outside
  rcases List.mem_cons.mp (List.mem_toFinset.mp qm) with same|mem
  · subst q
    exact (mem_sdiff.mp outside).2 (by decide : 31 ∈ clvDrop true)
  exact disjoint_left.mp dis (List.mem_toFinset.mpr mem) outside

/-- Discard any collection of checked Selago groups. The original mask
continues to certify membership in lotChosen. -/
theorem swx_select (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ha : b = true ↔ n.factorization 11 = 2)
    (W : List SliEntry) (ready : ∀ z ∈ W, swxReady b z)
    (tests : ∀ z ∈ W, swxCheck b z = true) :
    let h := chvVector (sourceForest n S 2) 53
    ∃ M, (h,M) ∈ sgoGroups b ∧ (h,M) ∉ W ∧ ∃ A ∈ M, A.toFinset ⊆ lotChosen n S ∧
      Disjoint A.toFinset (kdnOutside n S b) := by
  intro h
  obtain ⟨_, _, _, M, hit, A, pick, sub, dis⟩ := sldx_complete D large cost ha
  refine ⟨M, hit, ?_, A, pick, sub, dis⟩
  intro listed
  obtain ⟨B, member, sep⟩ := swx_mask pick dis
  exact stx_reject (n := n) (S := S) (b := b) (A := B) (M := swxMasks b M)
    (more := paePlain) (f := 3) D large cost ha member sep
    (ready (h,M) listed) pae_plain (tests (h,M) listed)

#print axioms swx_mask
#print axioms swx_select

end FiveSeedForest
