import ZamiaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def zamiaIndices (E D N : ℕ) : Finset ℕ :=
  (range N).filter fun i => ∃ d, PoppyBad (E+D*i) d

theorem zamia_basic (E D N : ℕ) : (zamiaIndices E D N).card ≤ N :=
  (card_le_card (filter_subset _ (range N))).trans (card_range _).le

theorem zamia_cover (pos : 0<D) (E N : ℕ) (high : 80≤t) (eq : r=t/5) :
    (zamiaIndices E D N).card ≤ 9*(2^r)^4*t+(zamiaSift E D N (2^r)).card := by
  let M := 9*(2^r)^4*t
  let S := zamiaSift E D N (2^r)
  have sub : zamiaIndices E D N ⊆ range M ∪ S.image (·+1) := by
    intro i hi
    obtain ⟨sz,d,bad⟩ := mem_filter.mp hi
    have ilt := mem_range.mp sz
    have le : i ≤ E+D*i := (Nat.le_mul_of_pos_left i pos).trans (Nat.le_add_left _ _)
    by_cases low : i < M
    · exact mem_union_left _ (mem_range.mpr low)
    have mp : 0 < M := by
      unfold M
      have : 0<t := by omega
      positivity
    have hit : i-1+1=i := by omega
    refine mem_union_right _ (mem_image.mpr ⟨i-1,mem_filter.mpr
      ⟨mem_range.mpr (by omega),?_⟩,hit⟩)
    intro p hp pp
    rw [hit]
    intro dv
    exact low (le.trans_lt (zamia_small bad pp.one_lt dv high eq hp))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  exact Nat.add_le_add_left card_image_le _

theorem zamia_scaled (pos : 0<D) (E : ℕ) (high : 80≤t) (low : 2^t≤N) :
    (t:ℚ)*(zamiaIndices E D N).card ≤ (1+(1365/64)*aniseSigma (6*D))*N := by
  let r := t/5
  let M := 9*(2^r)^4*t
  let S := zamiaSift E D N (2^r)
  obtain ⟨_,tr,cap⟩ := zamia_cutoff high (rfl : r=t/5)
  have size : 64*(2^r)^4 ≤ N := by
    rw [show (64:ℕ)=2^6 by decide,←pow_mul,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 6+r*4≤t by unfold r;omega)).trans low
  have sub : ((zamiaIndices E D N).card:ℚ) ≤ M+(S.card:ℚ) := by
    exact_mod_cast zamia_cover pos E N high (rfl : r=t/5)
  have start : (t:ℚ)*M ≤ N := by exact_mod_cast cap.trans low
  have step : 4*(t:ℚ)*S.card ≤ 21*r*(S.card:ℚ) := by
    exact_mod_cast Nat.mul_le_mul_right S.card tr
  have surv : (r:ℚ)*S.card ≤ (65/16)*aniseSigma (6*D)*N := zamia_survivors pos size E
  apply (mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg t)).trans
  linarith

#print axioms zamia_basic
#print axioms zamia_cover
#print axioms zamia_scaled

end FiveSeedForest
