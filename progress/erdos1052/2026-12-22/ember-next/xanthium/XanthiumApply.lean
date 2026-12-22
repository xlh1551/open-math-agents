import XanthiumCoefficient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem xanthium_apply (lim : WisteriaQuadratic (c*k+3) D K)
    (bad : PoppyBad e d) (large : 8*(c*k+3)≤e)
    (amp : A≤2^r) (kp : k≤P) (qp : c*k+3≤P)
    (shape : ValerianShape A c k r w q)
    (quad : (q:ℤ)*d ≡ 1+2^(2*r+3)*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^bayWidth d]) :
    w≤D*(r+(P+3))+K ∨ bayWidth d<(D+1)*w := by
  have base : ((2:ℤ)^(r+3)).natAbs≤(2:ℕ)^(r+(P+3)) := by
    rw [Int.natAbs_pow]
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)
  have hb := xanthium_coeff amp kp qp
  rcases shape with neg|pos
  · rw [neg] at quad
    exact lim _ _ _ e d w _ bad large (by rw [Int.natAbs_neg];exact base) hb (by omega) quad
  rw [pos] at quad
  exact lim _ _ _ e d w _ bad large base hb (by omega) quad

#print axioms xanthium_apply

end FiveSeedForest
