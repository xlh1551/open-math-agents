import XimeniaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S B E : Finset ℕ} {f : ℕ → ℤ} {a b c : ℤ}

theorem xm_rect (bs : B⊆S) (es : E⊆S) (a : ℤ) (f : ℕ → ℤ) :
    (∑ p ∈ S ×ˢ S, if p ∈ B ×ˢ E then a*f p.1*f p.2 else 0) =
      a*(∑ i ∈ B, f i)*(∑ j ∈ E, f j) := by
  have sub : B ×ˢ E ⊆ S ×ˢ S := by
    intro p hp
    exact mem_product.mpr ⟨bs (mem_product.mp hp).1,es (mem_product.mp hp).2⟩
  rw [←sum_filter,filter_mem_eq_of_subset sub,sum_product]
  simp only [←mul_sum]
  rw [←sum_mul,←mul_sum]

theorem xm_cross (bs : B⊆S) (es : E⊆S) (apart : ∀ i ∈ B, i ∉ E)
    (low : 0<x) (free : ∀ i ∈ S, ¬(x≤ i ∧ i<y))
    (cuts : ∀ i ∈ S, ∀ j ∈ S, (x≤ i+j ∧ i+j<y) ↔ (i ∈ B ∧ j ∈ E) ∨ (i ∈ E ∧ j ∈ B))
    (a b c : ℤ) (f : ℕ → ℤ) :
    (∑ t ∈ xmTerms S, if x≤xmPlace t ∧ xmPlace t<y then xmTerm a b c f t else 0) =
      2*a*(∑ i ∈ B, f i)*(∑ j ∈ E, f j) := by
  have singles : (∑ i ∈ S, if x≤ i ∧ i<y then b*f i else 0)=0 :=
    sum_eq_zero fun i hi => if_neg (free i hi)
  simp only [xmTerms,sum_disjSum,sum_singleton]
  change (if x≤0 ∧ 0<y then c else 0) +
    ((∑ i ∈ S, if x≤ i ∧ i<y then b*f i else 0)+
     ∑ p ∈ S ×ˢ S, if x≤p.1+p.2 ∧ p.1+p.2<y then a*f p.1*f p.2 else 0) = _
  rw [if_neg (show ¬(x≤0 ∧ 0<y) by omega),singles,zero_add,zero_add]
  have eq : (∑ p ∈ S ×ˢ S, if x≤p.1+p.2 ∧ p.1+p.2<y then a*f p.1*f p.2 else 0) =
      (∑ p ∈ S ×ˢ S, if p ∈ B ×ˢ E then a*f p.1*f p.2 else 0)+
      (∑ p ∈ S ×ˢ S, if p ∈ E ×ˢ B then a*f p.1*f p.2 else 0) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    obtain ⟨ip,jp⟩ := mem_product.mp hp
    have no : ¬(p.1 ∈ B ∧ p.1 ∈ E) := fun h => apart _ h.1 h.2
    simp only [cuts _ ip _ jp,mem_product]
    split_ifs <;> first | rfl | exact (add_zero _).symm | exact (zero_add _).symm | (exfalso;tauto)
  rw [eq,xm_rect bs es,xm_rect es bs]
  ring

#print axioms xm_rect
#print axioms xm_cross

end FiveSeedForest
