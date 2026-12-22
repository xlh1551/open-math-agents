import VerbascumBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S : Finset ℕ}

def WwNonzero (S : Finset ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ B ⊆ S, B.Nonempty → (∑ i ∈ B, f i) ≠ 0

theorem ww_minimal (S : Finset ℕ) (f : ℕ → ℤ) :
    ∃ T ⊆ S, (∑ i ∈ T, f i) = (∑ i ∈ S, f i) ∧ WwNonzero T f := by
  let F := S.powerset.filter fun T => (∑ i ∈ T, f i) = ∑ i ∈ S, f i
  have nz : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S),rfl⟩⟩
  obtain ⟨T,mem,least⟩ := F.exists_min_image Finset.card nz
  obtain ⟨sub,eq⟩ := mem_filter.mp mem
  have inside := mem_powerset.mp sub
  refine ⟨T,inside,eq,?_⟩
  intro B h ne zero
  have smaller : T \ B ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans sdiff_subset inside),?_⟩
    have val := sum_sdiff (f:=f) h
    rwa [zero,add_zero,eq] at val
  have lt := least _ smaller
  rw [card_sdiff_of_subset h] at lt
  have := card_pos.mpr ne
  have := card_le_card h
  omega

theorem ww_middle (marks : XerMarked L H S) (le : H≤T) (room : 6*T≤L) :
    ∃ x ∈ S, 2*T≤x ∧ x<6*T := by
  by_contra! no
  have lim := marks (2*T) (4*T) (by omega)
    (fun i hi => by have := no i hi;omega)
  unfold XerLimits at lim
  omega

#print axioms ww_minimal
#print axioms ww_middle

end FiveSeedForest
