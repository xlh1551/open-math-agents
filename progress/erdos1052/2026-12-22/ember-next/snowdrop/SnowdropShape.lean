import SnowdropRate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem snowdrop_shape (H : GingerRecord e d j h u g m q k)
    (pr : P.natAbs≤R) (qr : Q≤R) (rp : 16≤R)
    (time : w=Nat.log 2 e/2) (sc : u=t+2*w)
    (xv : X.natAbs=2^((u+3)/2)) (tiny : 2^t≤4*R)
    (inv : P*(q+X) ≡ Q [ZMOD 2^(Nat.log 2 e)]) :
    ∃ α β : ℤ, α.natAbs≤R^2 ∧ (β*Q).natAbs≤R^4 ∧
      α*2^w= -(P*X) ∧ P*q=(Q:ℤ)+α*2^w+β*(2^w)^2 := by
  obtain ⟨small,eq,_⟩ := kale_ginger H
  have := H.dist
  have high := marigold_power sc eq rp tiny
  obtain ⟨α,ha,ab⟩ := marigold_alpha xv (by omega) high pr
  obtain ⟨β,hb,bb⟩ := marigold_beta pr qr rp time sc (by omega : (u+3)/2≤u)
    xv (by omega) tiny inv
  exact ⟨α,β,ab,bb,ha,by rw [ha,hb];ring⟩

#print axioms snowdrop_shape

end FiveSeedForest
