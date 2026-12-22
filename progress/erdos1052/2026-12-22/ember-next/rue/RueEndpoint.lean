import RueWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem rue_near (bad : PoppyBad e d) (ep : e.Prime)
    (large : 56≤a) (left : 2^a≤e+15) (right : e≤2^a+15) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d)+475 := by
  intro s
  by_cases above : 2^a≤e
  · have sa : a≤s := Nat.le_log_of_pow_le (by decide : 1<2) above
    have := Nat.pow_le_pow_right (by decide : 0<2) sa
    unfold s at this
    have step := quinoa_offset (L:=4) bad ep (by omega)
    dsimp only at step
    unfold s
    omega
  have step := rue_below (L:=4) (c:=2^a-e) bad ep large (by omega) (by omega) (by omega) (by omega)
  dsimp only at step
  unfold s
  omega

theorem rue_eventually (b : ℕ) :
    ∃ s₀ : ℕ, ∀ a e d : ℕ, PoppyBad e d → e.Prime → 56≤a →
      2^a≤e+15 → e≤2^a+15 → s₀≤Nat.log 2 e →
      2*bayWidth d+Nat.log 2 e+b≤e := by
  refine ⟨2^((5*b+492)/18),?_⟩
  intro a e d bad ep large left right high
  have step := rue_near bad ep large left right
  dsimp only at step
  have := Nat.le_log_of_pow_le (by decide : 1<2) high
  have pos : 0<2^((5*b+492)/18) := by positivity
  omega

theorem rue_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (large : 56≤a)
    (left : 2^a≤padicValNat 2 n+15) (right : padicValNat 2 n≤2^a+15)
    (narrow : 5*(padicValNat 2 n-2*bayWidth d)+475<
      5*Nat.log 2 (padicValNat 2 n)+18*Nat.log 2 (Nat.log 2 (padicValNat 2 n))) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  exact narrow.not_ge (rue_near (d:=d) ⟨n,S,D,free,rfl,bad⟩ ep large left right)

#print axioms rue_near
#print axioms rue_eventually
#print axioms rue_height

end FiveSeedForest
