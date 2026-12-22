import ZephyrTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zephyr_norm {S : Finset ℕ} (ok : ZephyrValid g S) (x : ℕ) :
    |zephyrForm S g x|≤1 := by
  unfold zephyrForm
  rw [Finset.abs_prod]
  apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
  intro p hp
  exact zephyr_abs (ok p hp).2.1 (ok p hp).2.2 x

theorem zephyr_correlation {S T : Finset ℕ} (hs : ZephyrValid g S)
    (ht : ZephyrValid g T) (N : ℕ) :
    let L := ∏p∈S∪T,p
    ∑ x∈range N, zephyrForm S g (x+1)*zephyrForm T g (x+1) ≤
      (N:ℚ)*(if S=T then (2:ℚ)^S.card/L else 0)+L := by
  intro L
  have ok : ZephyrValid g (S∪T) := by
    intro p hp
    exact (mem_union.mp hp).elim (hs p) (ht p)
  have pos : 0<L := Finset.prod_pos fun p hp => (ok p hp).1.pos
  let f := fun x => zephyrForm S g x * zephyrForm T g x
  have per : ZephyrLocal L f := by
    intro x y eq
    unfold f
    rw [←zephyr_pair,←zephyr_pair S T g y]
    exact zephyr_local_product (S:=S∪T) (f:=zephyrPair S T g)
      (fun p _ _ _ h => congrArg₂ (·*·) (zephyr_part_local S g p h)
        (zephyr_part_local T g p h)) eq
  apply zephyr_tail (f:=f) pos per
  · intro x
    exact (le_abs_self _).trans (by
      unfold f
      rw [abs_mul]
      exact mul_le_one₀ (zephyr_norm hs x) (abs_nonneg _) (zephyr_norm ht x))
  · split <;> positivity
  split
  · next eq =>
      subst T
      have nz : (L:ℚ)≠0 := by positivity
      rw [mul_div_cancel₀ _ nz]
      unfold f L
      rw [union_idempotent]
      exact zephyr_diagonal hs
  · next ne =>
      rw [mul_zero]
      exact (zephyr_orthogonal ne ok).le

#print axioms zephyr_norm
#print axioms zephyr_correlation

end FiveSeedForest
