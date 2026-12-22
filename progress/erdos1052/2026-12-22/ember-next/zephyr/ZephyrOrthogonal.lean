import ZephyrMix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ZephyrValid (g : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p∈S, Nat.Prime p ∧ 4<p ∧ g%p≠4

theorem zephyr_mismatch {S T : Finset ℕ} (ne : S≠T) :
    ∃ p∈S∪T, (p∈S ∧ p∉T) ∨ (p∉S ∧ p∈T) := by
  by_contra h
  apply ne
  ext p
  constructor
  · intro hp
    by_contra no
    exact h ⟨p,mem_union_left _ hp,Or.inl ⟨hp,no⟩⟩
  intro hp
  by_contra no
  exact h ⟨p,mem_union_right _ hp,Or.inr ⟨no,hp⟩⟩

theorem zephyr_orthogonal {S T : Finset ℕ} (ne : S≠T)
    (ok : ZephyrValid g (S∪T)) :
    ∑ x∈range (∏p∈S∪T,p), zephyrForm S g x*zephyrForm T g x = 0 := by
  have per : ∀p∈S∪T,ZephyrLocal p (zephyrPair S T g p) := by
    intro p _ x y eq
    unfold zephyrPair
    rw [zephyr_part_local S g p eq,zephyr_part_local T g p eq]
  simp only [←zephyr_pair]
  rw [zephyr_product _ _ (fun p hp => (ok p hp).1) per]
  obtain ⟨p,hp,diff⟩ := zephyr_mismatch ne
  apply prod_eq_zero hp
  obtain ⟨pp,big,_⟩ := ok p hp
  rcases diff with ⟨a,b⟩|⟨a,b⟩ <;> simpa [zephyrPair,zephyrPart,a,b] using zephyr_zero pp big g

#print axioms zephyr_mismatch
#print axioms zephyr_orthogonal

end FiveSeedForest
