import AlliumNormShell

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {T : ℕ} {S : Finset (ℕ×ℕ)}

theorem allm_forward_card (sub : S⊆(Icc 1 T) ×ˢ (Icc 1 T)) :
    (allmForward S).card≤24*T^2*(Nat.log 2 T+1) := by
  have marks : ∀ a∈allmForward S, ∃ w∈allmCodes T, AllmFits a w :=
    fun _ ha => allm_encode sub ha
  choose! f marks' using marks
  refine le_trans ?_ (allm_codes_card T)
  apply card_le_card_of_injOn f
  · exact fun a ha => (marks' a ha).1
  intro a ha b hb same
  have first := (marks' a ha).2
  rw [same] at first
  exact allm_unique first (marks' b hb).2

theorem allm_vertical {z w : ℕ×ℕ} (eq : allmNorm z=allmNorm w) (same : z.1=w.1) :
    z=w := by
  have rev : z.2^2+z.2*z.1+z.1^2=w.2^2+w.2*w.1+w.1^2 := by
    unfold allmNorm at eq
    nlinarith only [eq]
  apply Prod.ext same
  rcases lt_trichotomy z.2 w.2 with lt|rfl'|gt
  · have := allm_down rev.symm lt
    omega
  · exact rfl'
  · have := allm_down rev gt
    omega

theorem allm_partition (S : Finset (ℕ×ℕ)) :
    allmPairs S ⊆ ((allmForward S) ∪ (allmForward S).image Prod.swap) ∪
      S.image (fun z => (z,z)) := by
  rintro ⟨z,w⟩ pair
  obtain ⟨mem,eq⟩ := mem_filter.mp pair
  obtain ⟨hz,hw⟩ := mem_product.mp mem
  change allmNorm z=allmNorm w at eq
  rcases lt_trichotomy z.1 w.1 with lt|same|gt
  · have rev : (w,z)∈allmForward S :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hw,hz⟩,eq.symm⟩,lt⟩
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(w,z),rev,rfl⟩))
  · have zw := allm_vertical eq same
    exact mem_union_right _ (mem_image.mpr ⟨z,hz,by rw [zw]⟩)
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨pair,gt⟩))

theorem allm_energy (sub : S⊆(Icc 1 T) ×ˢ (Icc 1 T)) :
    (allmPairs S).card≤49*T^2*(Nat.log 2 T+1) := by
  have pieces := (card_le_card (allm_partition S)).trans (card_union_le _ _)
  have side := (card_union_le (allmForward S) ((allmForward S).image Prod.swap)).trans
    (Nat.add_le_add_left (card_image_le) _)
  have diagonal : (S.image fun z => (z,z)).card≤T^2 := by
    have bound := card_le_card sub
    rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,←pow_two] at bound
    exact card_image_le.trans bound
  have fwd := allm_forward_card sub
  have extra := Nat.le_mul_of_pos_right (T^2) (by omega : 0<Nat.log 2 T+1)
  rw [mul_assoc 24] at fwd
  rw [mul_assoc 49]
  omega

#print axioms allm_forward_card
#print axioms allm_vertical
#print axioms allm_partition
#print axioms allm_energy

end FiveSeedForest
