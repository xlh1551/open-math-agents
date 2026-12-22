import ZephyrOrthogonal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zephyr_diagonal {S : Finset ℕ} (ok : ZephyrValid g S) :
    ∑ x∈range (∏p∈S,p), zephyrForm S g x * zephyrForm S g x ≤ (2:ℚ)^S.card := by
  let f := fun p x => zephyrWeight g p x * zephyrWeight g p x
  have per : ∀ p∈S, ZephyrLocal p (f p) := by
    intro p _ x y eq
    unfold f
    rw [zephyr_periodic g p eq]
  unfold zephyrForm
  simp only [←prod_mul_distrib]
  rw [zephyr_product S f (fun p hp => (ok p hp).1) per]
  apply le_trans _ (le_of_eq (prod_const (s:=S) (b:=(2:ℚ))))
  apply prod_le_prod
  · exact fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  intro p hp
  obtain ⟨pp,big,ne⟩ := ok p hp
  exact zephyr_second_le pp big ne

#print axioms zephyr_diagonal

end FiveSeedForest
