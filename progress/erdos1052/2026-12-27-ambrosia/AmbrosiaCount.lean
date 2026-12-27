import AmbrosiaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem amb_count (R r J : ℕ) :
    (alcPairs (2*R) 0 0 J).card ≤ (ambSet R r J).card + 2*J +
      2^(31*r)*J + (amyBad R r J).card := by
  let edgeX := ({J} : Finset ℕ) ×ˢ Icc 1 J
  let edgeY := Icc 1 J ×ˢ ({J} : Finset ℕ)
  let strip := Icc 1 (2^(31*r)) ×ˢ Icc 1 J
  have cover : alcPairs (2*R) 0 0 J ⊆
      (ambSet R r J ∪ (edgeX ∪ edgeY)) ∪ (strip ∪ amyBad R r J) := by
    intro z hz
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hz).1
    have xle := (mem_Icc.mp hx).2
    have yle := (mem_Icc.mp hy).2
    simp only [mem_union]
    by_cases hit : z ∈ amyBad R r J
    · exact Or.inr (Or.inr hit)
    by_cases lo : z.1 ≤ 2^(31*r)
    · exact Or.inr (Or.inl (mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hx).1, lo⟩, hy⟩))
    by_cases right : z.1 = J
    · exact Or.inl (Or.inr (Or.inl (mem_product.mpr ⟨mem_singleton.mpr right, hy⟩)))
    by_cases top : z.2 = J
    · exact Or.inl (Or.inr (Or.inr (mem_product.mpr ⟨hx, mem_singleton.mpr top⟩)))
    exact Or.inl (Or.inl (mem_filter.mpr ⟨hz, lt_of_not_ge lo, by omega, by omega, hit⟩))
  have cx : edgeX.card = J := by simp [edgeX, Nat.card_Icc]
  have cy : edgeY.card = J := by simp [edgeY, Nat.card_Icc]
  have cs : strip.card = 2^(31*r)*J := by simp [strip, card_product, Nat.card_Icc]
  calc
    _ ≤ ((ambSet R r J ∪ (edgeX ∪ edgeY)) ∪ (strip ∪ amyBad R r J)).card := card_le_card cover
    _ ≤ ((ambSet R r J).card + (edgeX ∪ edgeY).card) + (strip.card + (amyBad R r J).card) :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
    _ ≤ _ := by
      have edges := card_union_le edgeX edgeY
      omega

theorem amb_many {R r J : ℕ} (rp : 0<R)
    (period : ∀ p : ℕ, p.Prime → p≤400 → p∣2*R) (side : 8*(2*R)≤J)
    (large : 1000*R≤r) (size : 2^(64*r)≤J) (bad : 800*(amyBad R r J).card≤707*J^2) :
    J^2≤20*(ambSet R r J).card := by
  have largeJ : 300 ≤ J := calc
    300 ≤ 2^9 := by decide
    _ ≤ 2^(64*r) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ J := size
  have scale : 128*2^(31*r) ≤ J := calc
    128*2^(31*r) = 2^(31*r+7) := by rw [pow_add, show (2 : ℕ)^7 = 128 by decide, mul_comm]
    _ ≤ 2^(64*r) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ J := size
  have scale' : 100*2^(31*r) ≤ J := (Nat.mul_le_mul_right _ (by decide : 100 ≤ 128)).trans scale
  have stripBound : 100*(2^(31*r)*J) ≤ J^2 := by
    rw [← mul_assoc, pow_two]
    exact Nat.mul_le_mul_right J scale'
  have edgeBound : 300*J ≤ J^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right J largeJ
  have loss := allm_losses (P := 2*R) (x := 400) (J := J) (by omega)
    (fun p pp hp => (period p pp hp).trans (dvd_mul_left (2*R) 8)) side
  have count := amb_count R r J
  omega

#print axioms amb_count
#print axioms amb_many

end FiveSeedForest
