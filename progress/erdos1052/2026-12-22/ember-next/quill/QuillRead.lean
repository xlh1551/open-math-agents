import QuillCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def quillAll (k : ℕ) := (range 17017).biUnion fun r => quillWords r k

theorem quill_all_mem (H : QuillPath p) (k : ℕ) :
    (p-1)%2^k∈quillAll k := by
  have mem : (p+1)%17017∈range 17017 := mem_range.mpr (Nat.mod_lt _ (by decide))
  unfold quillAll
  generalize range 17017 = S at mem ⊢
  exact mem_biUnion.mpr ⟨_,mem,quill_mem H k⟩

theorem quill_all_count (k : ℕ) : 33^k*(quillAll k).card≤776057*40^k := by
  have sum : ∑z∈range 17017,quillWeight z=776057 := (quill_sum 17).trans quill_total_weight
  have bd := sum_le_sum (s:=range 17017) (fun r hr => quill_count k r (mem_range.mp hr))
  rw [←Finset.mul_sum,←Finset.sum_mul,sum] at bd
  unfold quillAll
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  exact bd

#print axioms quill_all_mem
#print axioms quill_all_count

end FiveSeedForest
