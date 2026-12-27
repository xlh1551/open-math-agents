import AnthyllisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem atr_small {N s : ℕ} (W : Finset ℕ) (sp : 0 < s) (room : 2^(512*(31*s)) ≤ N)
    (cut : ∀ e ∈ W, e ≤ 2^(2*(31*s))) : W.card^2*s^3 ≤ N^2 := by
  let X : ℕ := 2^(2*(31*s))
  have sub : W ⊆ range (X+1) := fun e he => mem_range.mpr (Nat.lt_succ_of_le (cut e he))
  have card : W.card ≤ 2*X := by
    have le := card_le_card sub
    rw [card_range] at le
    have pos : 0 < X := by dsimp only [X]; positivity
    omega
  have sle : s ≤ 2^s := Nat.lt_two_pow_self.le
  calc
    _ ≤ (2*X)^2*(2^s)^3 := Nat.mul_le_mul (Nat.pow_le_pow_left card _) (Nat.pow_le_pow_left sle _)
    _ = (2 : ℕ)^(127*s+2) := by
      dsimp only [X]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ (2^(512*(31*s)))^2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ N^2 := Nat.pow_le_pow_left room _

theorem atr_join {U V W : Finset ℕ} {N s : ℕ} {ρ : ℚ}
    (low : 0 ≤ ρ) (hi : ρ ≤ 1) (cover : W ⊆ U ∪ V)
    (small : U.card^2*s^3 ≤ N^2) (large : (V.card : ℚ)^2*(s : ℚ)^3*ρ^4 ≤ 64*(N : ℚ)^2) :
    (W.card : ℚ)^2*(s : ℚ)^3*ρ^4 ≤ 130*(N : ℚ)^2 := by
  have cardNat := (card_le_card cover).trans (card_union_le U V)
  have card : (W.card : ℚ) ≤ (U.card : ℚ) + (V.card : ℚ) := by exact_mod_cast cardNat
  have smallQ : (U.card : ℚ)^2*(s : ℚ)^3 ≤ (N : ℚ)^2 := by exact_mod_cast small
  have smallWeighted : (U.card : ℚ)^2*(s : ℚ)^3*ρ^4 ≤ (N : ℚ)^2 :=
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ low hi)).trans smallQ
  have sqBound : (W.card : ℚ)^2 ≤ 2*((U.card : ℚ)^2 + (V.card : ℚ)^2) := by
    refine (pow_le_pow_left₀ (by positivity) card 2).trans ?_
    nlinarith only [sq_nonneg ((U.card : ℚ) - (V.card : ℚ))]
  calc
    _ ≤ 2*((U.card : ℚ)^2+(V.card : ℚ)^2)*(s : ℚ)^3*ρ^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sqBound (by positivity)) (pow_nonneg low _)
    _ = 2*((U.card : ℚ)^2*(s : ℚ)^3*ρ^4 + (V.card : ℚ)^2*(s : ℚ)^3*ρ^4) := by ring
    _ ≤ 2*((N : ℚ)^2+64*(N : ℚ)^2) := mul_le_mul_of_nonneg_left (add_le_add smallWeighted large) (by norm_num)
    _ = _ := by ring

#print axioms atr_small
#print axioms atr_join

end FiveSeedForest
