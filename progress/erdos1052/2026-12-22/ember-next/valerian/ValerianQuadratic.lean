import ValerianShape

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem valerian_quad (H : PeonyLower e d j h u q)
    (range : u=a+r) (split : a=2*w+r+3) :
    (q:ℤ)*d ≡ 1+2^(2*r+3)*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^j] := by
  have hit := Int.natCast_modEq_iff.mpr H.main.symm
  push_cast at hit
  have uv : (2:ℤ)^u=2^(2*r+3)*(2^w)^2 := by
    rw [←pow_mul,←pow_add,show 2*r+3+w*2=u by omega]
  rw [mul_comm (d:ℤ),uv,add_comm _ 1] at hit
  exact hit

def ValerianLimit (A c k r K : ℕ) : Prop :=
  ∀ (e d q w : ℕ), PoppyBad e d → k%4=2 → 8*(c*k+3)≤e →
    ValerianShape A c k r w q →
    (q:ℤ)*d ≡ 1+2^(2*r+3)*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^bayWidth d] →
    w<K ∨ bayWidth d<K*w

theorem valerian_fixed (A c k r : ℕ) : ∃ K : ℕ, ValerianLimit A c k r K := by
  by_cases par : k%4=2
  · have odd : Odd (c*k+3) := by
      apply Nat.odd_iff.mpr
      rw [Nat.add_mod,Nat.mul_mod,show k%2=0 by omega,mul_zero]
      decide
    have gt : 1<c*k+3 := by omega
    obtain ⟨L,left⟩ := ulmus_quadratic odd gt (2*r+3) (-2^(r+3)) (valerianBeta A k r)
    obtain ⟨R,right⟩ := ulmus_quadratic odd gt (2*r+3) (2^(r+3)) (valerianBeta A k r)
    refine ⟨max L R,?_⟩
    intro e d q w bad _ high shape quad
    rcases shape with neg|pos
    · rw [neg] at quad
      have := Nat.mul_le_mul_right w (le_max_left L R)
      have := left e d w bad high quad
      omega
    rw [pos] at quad
    have := Nat.mul_le_mul_right w (le_max_right L R)
    have := right e d w bad high quad
    omega
  exact ⟨0,fun _ _ _ _ _ hk => (par hk).elim⟩

#print axioms valerian_quad
#print axioms valerian_fixed

end FiveSeedForest
