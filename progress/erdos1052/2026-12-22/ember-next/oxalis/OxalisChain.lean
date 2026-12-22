import OxalisMotion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure OxalRates (C B J K L M : ℕ) : Prop where
  base : B%16∈oxalBases C
  parity : B%16=14 ∨ J%2=1
  first : K%16=oxalStep C (B%16) (J%16)
  second : L%16=oxalMid C (B%16) (K%16)
  third : M%16=oxalStep C (B%16) (L%16)

structure OxalChain (C G A a c J K L M : ℕ) : Prop where
  first : OxalPair C G A (A*a) J
  second : OxalPair C G (A*a) (A*(a^2+c)) K
  third : OxalPair C G (A*(a^2+c)) (A*(a^3+3*a*c)) L
  fourth : OxalPair C G (A*(a^3+3*a*c)) (A*(a^4+6*a^2*c+2*c^2)) M

theorem oxal_refute {J K : ℕ} (b : OxalFive X A a c)
    (kp : 0<k) (room : 2^k*16∣X) (h : OxalMod C (2^k))
    (rate : OxalRates C B J K L M) (pairs : OxalChain C (2^k) A a c J K L M)
    (oa : Odd A) (odd : Odd a) (even : 2∣c) : False := by
  have f₂ : Odd (a^2+c) := by
    have := oxal_sq odd
    exact Nat.odd_iff.mpr (by omega)
  have f₃ : Odd (a^3+3*a*c) := by
    have := Nat.odd_iff.mp (odd.pow : Odd (a^3))
    have := dvd_mul_of_dvd_right even (3*a)
    exact Nat.odd_iff.mpr (by omega)
  have f₄ : Odd (a^4+6*a^2*c+2*c^2) := by
    have := Nat.odd_iff.mp (odd.pow : Odd (a^4))
    have := dvd_mul_of_dvd_right even (6*a^2)
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨x₀,b₀⟩ := oxal_node b.zero oa kp room
  obtain ⟨x₁,b₁⟩ := oxal_node b.one (oa.mul odd) kp room
  obtain ⟨x₂,b₂⟩ := oxal_node b.two (oa.mul f₂) kp room
  obtain ⟨x₃,b₃⟩ := oxal_node b.three (oa.mul f₃) kp room
  obtain ⟨x₄,b₄⟩ := oxal_node b.four (oa.mul f₄) kp room
  have no := oxal_empty C h.row _ rate.base (J%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (by have := rate.parity;omega) _ b₀.bits
  dsimp only at no
  rw [←oxal_motion h b₀ b₁ pairs.first,←rate.first,
    ←oxal_motion h b₁ b₂ pairs.second,←rate.second,
    ←oxal_motion h b₂ b₃ pairs.third,←rate.third,←oxal_motion h b₃ b₄ pairs.fourth] at no
  exact no b₁.bits b₂.bits b₃.bits b₄.bits

#print axioms oxal_refute

end FiveSeedForest
