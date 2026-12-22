import XeranthemumHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def YellowTop (b t z q : ℕ) : Prop :=
  (t=0 ∧ q<2^b) ∨ (0<t ∧ ∃V : ℕ,
    z%2^t+V/2^b+1=2*2^t ∧ V<2*2^(b+t) ∧
    V^2<4*2^(b+t)*q ∧ 4*2^(b+t)*q<V^2+8*2^(b+t))

attribute [local irreducible] quillSamples

theorem yellow_top (band : LantanaBand d j a D k q) (path : QuillPath d)
    (ma : k+2≤a) (cap : q<2^(k+2)) (b : ℕ) :
    ∃z∈quillSamples (k+2-b), YellowTop b (k+2-b) z q := by
  by_cases short : k+2≤b
  · exact ⟨_,quill_sample path _ 0,Or.inl ⟨by omega,
      cap.trans_le (Nat.pow_le_pow_right (by decide) short)⟩⟩
  let t := k+2-b
  obtain ⟨z,hz,word⟩ := quill_word band path (by unfold t;omega : t≤a) le_rfl
  obtain ⟨lo,hi⟩ := orchid_scale band ma
  refine ⟨z,hz,Or.inr ⟨by omega,D/2^(a-(k+2)),?_,?_,?_,?_⟩⟩
  · rw [Nat.div_div_eq_div_mul,←pow_add,show a-(k+2)+b=a-t by unfold t;omega]
    exact word
  · rw [show b+(k+2-b)=k+2 by omega]
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le ma]
    exact band.high
  · rw [show b+(k+2-b)=k+2 by omega];exact lo
  · rw [show b+(k+2-b)=k+2 by omega];exact hi

#print axioms yellow_top

end FiveSeedForest
