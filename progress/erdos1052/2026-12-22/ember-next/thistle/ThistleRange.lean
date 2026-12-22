import ThistleUnit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thistle_range (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y)
    (le : l+3≤j) (lim : l+3≤n) (eq : d-1=2^l*z) (odd : Odd z) :
    l≤v ∧ v≤l+1 := by
  have bits := thistle_odd (thistle_strip H.legal eq) odd
  have dm : d ≡ 1 [MOD 8] := H.eight
  have zm : z ≡ 7 [MOD 8] := by unfold Nat.ModEq;omega
  have red : (z*(d^2+d+1))%8=5 :=
    zm.mul (((dm.pow 2).add dm).add_right 1)
  constructor
  · by_contra! tiny
    by_cases small : v+2≤l
    · apply thistle_below H T (by omega) (by omega)
      rw [eq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 small) _
    have hit := thistle_digit H T (show v+3≤j by omega) (by omega) le_rfl
    rw [eq,show l=v+1 by omega,pow_succ 2 v,pow_add 2 v 3,show (2:ℕ)^3=8 by decide,
      show 2^v*2*z*(d^2+d+1)+2^v=2^v*(2*(z*(d^2+d+1))+1) by ring] at hit
    exact thistle_forbid T.legal hit (Or.inr (by omega))
  · by_contra! big
    have hit := thistle_digit H T le lim (by omega)
    obtain ⟨b,hb⟩ := pow_dvd_pow 2 (show l+2≤v by omega)
    rw [pow_add,show (2:ℕ)^2=4 by decide] at hb
    rw [eq,hb,pow_add,show (2:ℕ)^3=8 by decide,
      show 2^l*z*(d^2+d+1)+2^l*4*b=2^l*(z*(d^2+d+1)+4*b) by ring] at hit
    exact thistle_forbid T.legal hit (Or.inl (by omega))

#print axioms thistle_range

end FiveSeedForest
