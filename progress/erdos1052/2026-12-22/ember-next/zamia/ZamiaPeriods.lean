import ZamiaMix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ZamiaValid (D : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p∈S, Nat.Prime p ∧ p.Coprime D

theorem zamia_orthogonal (E : ℕ) {S T : Finset ℕ} (ne : S≠T)
    (ok : ZamiaValid D (S∪T)) :
    ∑ x∈range (∏p∈S∪T,p), zamiaForm S D E x*zamiaForm T D E x = 0 := by
  have per : ∀p∈S∪T,ZephyrLocal p (zamiaPair S T D E p) := by
    intro p _ x y eq
    unfold zamiaPair
    rw [zamia_part_local S D E p eq,zamia_part_local T D E p eq]
  simp only [←zamia_pair]
  rw [zephyr_product _ _ (fun p hp => (ok p hp).1) per]
  obtain ⟨p,hp,diff⟩ := zephyr_mismatch ne
  apply prod_eq_zero hp
  obtain ⟨pp,co⟩ := ok p hp
  rcases diff with ⟨a,b⟩|⟨a,b⟩ <;> simpa [zamiaPair,zamiaPart,a,b] using zamia_zero pp co E

theorem zamia_diagonal {S : Finset ℕ} (ok : ZamiaValid D S) :
    ∑ x∈range (∏p∈S,p), zamiaForm S D E x * zamiaForm S D E x ≤ 1 := by
  let f := fun p x => zamiaWeight D E p x * zamiaWeight D E p x
  have per : ∀ p∈S, ZephyrLocal p (f p) := by
    intro p _ x y eq
    unfold f
    rw [zamia_periodic D E p eq]
  unfold zamiaForm
  simp only [←prod_mul_distrib]
  rw [zephyr_product S f (fun p hp => (ok p hp).1) per]
  apply prod_le_one
  · exact fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  intro p hp
  obtain ⟨pp,co⟩ := ok p hp
  exact zamia_second pp co E

#print axioms zamia_orthogonal
#print axioms zamia_diagonal

end FiveSeedForest
