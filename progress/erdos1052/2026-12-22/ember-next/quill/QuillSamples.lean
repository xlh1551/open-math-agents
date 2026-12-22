import QuillBlocks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def quillSamples (n : ℕ) :=
  ((range 5) ×ˢ quillAll (n+4)).image fun c => (c.2/2^c.1)%2^n

attribute [local irreducible] quillAll in
theorem quill_sample (H : QuillPath p) (n i : ℕ) : (p-1)/2^i%2^n∈quillSamples n := by
  obtain ⟨y,l,path,le,eq⟩ := quill_shift H i
  refine mem_image.mpr ⟨(l,(y-1)%2^(n+4)),
    mem_product.mpr ⟨mem_range.mpr (by omega),quill_all_mem path _⟩,?_⟩
  dsimp only
  rw [eq]
  have cut (t : ℕ) : (t%2^(l+n))/2^l=t/2^l%2^n := by
    have pos : 0<2^l := by positivity
    rw [pow_add,Nat.mod_mul,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ pos),zero_add]
  rw [←cut,←cut (y-1),Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show l+n≤n+4 by omega))]

noncomputable def quillBuckets := poppyBlocks (poppyBlocks quillSamples)

theorem quill_samples (m : ℕ) : 33^m*(quillSamples m).card≤2^23*40^m := by
  have bd : (quillSamples m).card≤5*(quillAll (m+4)).card := by
    unfold quillSamples
    apply card_image_le.trans
    rw [card_product,card_range]
  have cap := Nat.mul_le_mul_left 5 (quill_all_count (m+4))
  rw [mul_left_comm 5,pow_add,pow_add] at cap
  have step : 5*776057*40^4≤2^23*(33:ℕ)^4 := by decide
  apply (Nat.mul_le_mul_left _ bd).trans
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(33:ℕ)^4)
  calc
    _ = 33^m*33^4*(5*(quillAll (m+4)).card) := by ring
    _ ≤ _ := cap
    _ = (5*776057*40^4)*40^m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ step
    _ = _ := by ring

theorem quill_words (t : ℕ) : 33^t*(quillBuckets t).card≤2^29*40^t :=
  quill_total _ (8*2^23) (quill_total _ (2^23) quill_samples) t

#print axioms quill_sample
#print axioms quill_samples
#print axioms quill_words

end FiveSeedForest
