import AnthyllisIndex
import AnthyllisLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {Z n q : ℕ} {S : Finset ℕ}

theorem aty_compare (s : ℕ) :
    (∏ p∈andmSet 1 (31*s),(1+(1:ℚ)/p))^4 ≤
    (∏ p∈andmSet 1 (31*s),(1+angRate p))*(∏ p∈andmSet 1 (31*s),(1+atyRate p))^2 := by
  rw [←prod_pow,←prod_pow,←prod_mul_distrib]
  apply prod_le_prod
  · exact fun _ _ => by positivity
  intro p hp
  obtain ⟨⟨pp,big,_⟩,_⟩ := andm_mem.mp hp
  exact aty_euler pp big

theorem aty_product (s : ℕ) (zp : 0<Z) (cover : AlyCover Z) :
    (s:ℚ)^3*(alyEuler Z)^4 ≤ (∏ p∈andmSet 1 (31*s),(1+atyRate p))^2 := by
  by_cases zero : s=0
  · rw [zero,Nat.cast_zero,zero_pow (by decide : 3≠0),zero_mul]
    exact sq_nonneg _
  have sp : 0<(s:ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero zero)
  have pr (p : ℕ) (hp : p∈andmSet 1 (31*s)) :
      p.Prime ∧ 256≤p ∧ p≤2^(2*(31*s)) := by
    obtain ⟨⟨pp,big,hi⟩,_⟩ := andm_mem.mp hp
    exact ⟨pp,by omega,hi⟩
  have upper := andm_euler _ pr (by positivity)
  push_cast at upper
  have pos := aly_euler_pos Z
  apply le_of_mul_le_mul_left _ (by positivity : 0<4096*(31*(s:ℚ)))
  calc
    _ ≤ (20*(s:ℚ)*alyEuler Z)^4 := by
      have h : 0≤(s:ℚ)^4*(alyEuler Z)^4 := by positivity
      linarith only [h]
    _ ≤ (∏ p∈andmSet 1 (31*s),(1+(1:ℚ)/p))^4 :=
      pow_le_pow_left₀ (by positivity) (aty_lower s zp cover) _
    _ ≤ _ := (aty_compare s).trans (mul_le_mul_of_nonneg_right upper (sq_nonneg _))

theorem aty_avoid (D : Data n S) (large : 17≤padicValNat 2 n)
    (qp : Nat.Prime q) (eq : 2^padicValNat 2 n+1=3*q)
    (s : ℕ) (high : 2^(2*(31*s))<padicValNat 2 n) :
    ∀ p∈andmSet 1 (31*s), ¬p∣padicValNat 2 n ∧
      (p%3=2 → ¬padicValNat 2 n ≡ 2 [MOD p]) := by
  intro p hp
  obtain ⟨⟨pp,big,hi⟩,_⟩ := andm_mem.mp hp
  exact aty_exclude D large qp eq pp big (hi.trans_lt high)

#print axioms aty_compare
#print axioms aty_product
#print axioms aty_avoid

end FiveSeedForest
