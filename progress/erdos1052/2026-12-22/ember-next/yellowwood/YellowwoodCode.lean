import YellowwoodRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

abbrev YellowCode := ℕ × (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ

noncomputable def yellowCodes (w : ℕ) : Finset YellowCode :=
  quillSamples w ×ˢ poppyBlocks quillSamples (w-yellowK (2*w)) ×ˢ
    range 2 ×ˢ range 2 ×ˢ range 4 ×ˢ range (2^(yellowK (2*w)+4))

def YellowFor (E D a w y i : ℕ) (c : YellowCode) : Prop :=
  ∃ d s r q k : ℕ, YlangRow (E+D*i) d s r q k c.2.2.1 ∧
    i<2^w ∧ r≤2*w ∧ yellowCut w y<s ∧
    (d-1)/2^(a+1)%2^w=c.1 ∧ YellowTop (s+yellowK r) c.2.1.1 c.2.1.2 q ∧
    s%2=c.2.2.2.1 ∧ r%4=c.2.2.2.2.1 ∧ yellowKey r k=c.2.2.2.2.2

attribute [local irreducible] quillAll quillSamples

theorem yellow_assign (bad : YlangBad (E+D*i) (2*w)) (hi : i<2^w)
    (late : yellowCut w y<Nat.log 2 (E+D*i)) (a : ℕ) :
    ∃c∈yellowCodes w, YellowFor E D a w y i c := by
  obtain ⟨d,s,r,q,k,z,short,row,t,limit,X,hx,top⟩ := yellow_row bad
  rw [←row.scale] at late
  have high := poppy_member quillSamples limit hx
  have low := quill_sample row.path w (a+1)
  have key : yellowKey r k<2^(yellowK (2*w)+4) :=
    (yellow_key r k).2.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (yellow_params short).1 _))
  refine ⟨((d-1)/2^(a+1)%2^w,(t,X),z,s%2,r%4,yellowKey r k),
    mem_product.mpr ⟨low,mem_product.mpr ⟨high,mem_product.mpr ⟨mem_range.mpr row.sign,
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),mem_range.mpr key⟩⟩⟩⟩⟩,
    d,s,r,q,k,row,hi,short,late,rfl,top,rfl,rfl,rfl⟩

#print axioms yellow_assign

end FiveSeedForest
