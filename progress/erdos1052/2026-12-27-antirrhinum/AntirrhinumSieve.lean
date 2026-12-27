import AntirrhinumCorrelation

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {W : Finset ℕ} {F : Finset (Finset ℕ)} {N D : ℕ}

theorem atr_union (pr : ∀ A∈F,∀ p∈A,Nat.Prime p ∧ 8192≤p)
    (size : ∀ A∈F,(∏ p∈A,p)≤D) {A B : Finset ℕ} (ha : A∈F) (hb : B∈F) :
    (∏ p∈A∪B,p)≤D^2 := by
  have pos : 0<∏ p∈A∩B,p :=
    prod_pos fun p hp => (pr A ha p (mem_inter.mp hp).1).1.pos
  calc
    _ ≤ (∏ p∈A∪B,p)*(∏ p∈A∩B,p) := Nat.le_mul_of_pos_right _ pos
    _ = (∏ p∈A,p)*(∏ p∈B,p) := prod_union_inter
    _ ≤ D^2 := by rw [sq];exact Nat.mul_le_mul (size A ha) (size B hb)

theorem atr_boundary (card : F.card≤D) (room : D^4≤N) :
    (F.card:ℚ)^2*(3*(N:ℚ)*(D:ℚ)^2)≤3*(N:ℚ)^2 := by
  have c : (F.card:ℚ)≤D := by exact_mod_cast card
  have r : (D:ℚ)^4≤N := by exact_mod_cast room
  calc
    _ ≤ (D:ℚ)^2*(3*(N:ℚ)*(D:ℚ)^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2) (by positivity)
    _ = 3*(N:ℚ)*(D:ℚ)^4 := by ring
    _ ≤ 3*(N:ℚ)*N := mul_le_mul_of_nonneg_left r (by positivity)
    _ = _ := by ring

-- Insert the unused second coordinate to apply AlnusReceiver, then cancel it.
theorem atr_sieve (pr : ∀ A∈F,∀ p∈A,Nat.Prime p ∧ 8192≤p)
    (size : ∀ A∈F,(∏ p∈A,p) ≤ D) (card : F.card≤D) (room : D^4≤N) (np : 0<N)
    (one : 1≤∑ A∈F,∏ p∈A,atyRate p) (sub : W⊆range N)
    (safe : ∀ e∈W,∀ A∈F,∀ p∈A, ¬p∣e ∧ (p%3=2 → ¬e ≡ 2 [MOD p])) :
    (W.card:ℚ)*(∑ A∈F,∏ p∈A,atyRate p)≤4*(N:ℚ) := by
  let G := ∑ A∈F,∏ p∈A,atyRate p
  have pos : 0<G := lt_of_lt_of_le (by norm_num : (0:ℚ)<1) one
  have dp : 0<D := by
    by_contra! bad
    have empty : F=∅ := card_eq_zero.mp (by omega)
    norm_num [empty] at one
  have enough := (Nat.pow_le_pow_right dp (by decide : 2≤4)).trans room
  have box : W ×ˢ range N ⊆ alnBox N := by
    intro z hz
    obtain ⟨x,y⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨sub x,y⟩
  have each : ∀ A∈F,∀ B∈F,(∑ z∈alnBox N,atrTerm A z*atrTerm B z) ≤
      (if A=B then (N:ℚ)^2*(∏ p∈A,atyRate p) else 0)+3*N*(D:ℚ)^2 := by
    intro A ha B hb
    exact atr_correlation (fun p hp => (mem_union.mp hp).elim (pr A ha p) (pr B hb p))
      (atr_union pr size ha hb) enough
  have mark : ∀ z∈W ×ˢ range N,∀ A∈F,atrTerm A z=∏ p∈A,atyRate p := by
    intro z hz A ha
    apply prod_congr rfl
    intro p hp
    obtain ⟨a,b⟩ := safe z.1 (mem_product.mp hz).1 A ha p hp
    exact atr_survive (pr A ha p hp).2 a b
  have bound := aln_receive (f:=atrTerm) (g:=fun A => ∏ p∈A,atyRate p) each box mark
  rw [card_product,card_range,Nat.cast_mul] at bound
  have err := atr_boundary card room
  have extra := mul_le_mul_of_nonneg_left one (sq_nonneg (N:ℚ))
  have nq : 0<(N:ℚ) := by exact_mod_cast np
  apply le_of_mul_le_mul_right _ (mul_pos nq pos)
  unfold G
  linarith only [bound,err,extra]

#print axioms atr_union
#print axioms atr_boundary
#print axioms atr_sieve

end FiveSeedForest
