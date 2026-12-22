import ZephyrMoment

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def zephyrPart (S : Finset ℕ) (g p x : ℕ) : ℚ :=
  if p∈S then zephyrWeight g p x else 1

def zephyrPair (S T : Finset ℕ) (g p x : ℕ) : ℚ :=
  zephyrPart S g p x * zephyrPart T g p x

def zephyrForm (S : Finset ℕ) (g x : ℕ) : ℚ :=
  ∏ p∈S,zephyrWeight g p x

theorem zephyr_part_local (S : Finset ℕ) (g p : ℕ) : ZephyrLocal p (zephyrPart S g p) := by
  intro x y eq
  unfold zephyrPart
  rw [zephyr_periodic g p eq]

theorem zephyr_part {S T : Finset ℕ} (sub : S⊆T) (g x : ℕ) :
    ∏ p∈T, zephyrPart S g p x = zephyrForm S g x := by
  unfold zephyrPart zephyrForm
  rw [←prod_filter,show T.filter (fun p => p∈S)=S by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩]

theorem zephyr_pair (S T : Finset ℕ) (g x : ℕ) :
    ∏ p∈S∪T,zephyrPair S T g p x = zephyrForm S g x * zephyrForm T g x := by
  unfold zephyrPair
  rw [prod_mul_distrib,zephyr_part (show S⊆S∪T from subset_union_left),
    zephyr_part (show T⊆S∪T from subset_union_right)]

#print axioms zephyr_part_local
#print axioms zephyr_part
#print axioms zephyr_pair

end FiveSeedForest
