import ZamiaLocal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def zamiaPart (S : Finset ℕ) (D E p x : ℕ) : ℚ :=
  if p∈S then zamiaWeight D E p x else 1

def zamiaPair (S T : Finset ℕ) (D E p x : ℕ) : ℚ :=
  zamiaPart S D E p x * zamiaPart T D E p x

def zamiaForm (S : Finset ℕ) (D E x : ℕ) : ℚ :=
  ∏ p∈S,zamiaWeight D E p x

theorem zamia_part_local (S : Finset ℕ) (D E p : ℕ) : ZephyrLocal p (zamiaPart S D E p) := by
  intro x y eq
  unfold zamiaPart
  rw [zamia_periodic D E p eq]

theorem zamia_part {S T : Finset ℕ} (sub : S⊆T) (D E x : ℕ) :
    ∏ p∈T, zamiaPart S D E p x = zamiaForm S D E x := by
  unfold zamiaPart zamiaForm
  rw [←prod_filter,show T.filter (fun p => p∈S)=S by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩]

theorem zamia_pair (S T : Finset ℕ) (D E x : ℕ) :
    ∏ p∈S∪T,zamiaPair S T D E p x = zamiaForm S D E x * zamiaForm T D E x := by
  unfold zamiaPair
  rw [prod_mul_distrib,zamia_part (show S⊆S∪T from subset_union_left),
    zamia_part (show T⊆S∪T from subset_union_right)]

#print axioms zamia_part_local
#print axioms zamia_part
#print axioms zamia_pair

end FiveSeedForest
