import QuinoaWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem quinoa_uniform (bad : PoppyBad e d) (ep : e.Prime)
    (near : e≤2^(Nat.log 2 e)+2^L) (high : 2^a≤Nat.log 2 e)
    (gain : 5*(b+L)+455≤18*a) : 2*bayWidth d+Nat.log 2 e+b≤e := by
  have aux := quinoa_offset bad ep near
  dsimp only at aux
  have step := Nat.le_log_of_pow_le (by decide : 1<2) high
  have sp : 0<2^a := by positivity
  omega

theorem quinoa_eventually (L b : ℕ) :
    ∃ s₀ : ℕ, ∀ e d : ℕ, PoppyBad e d → e.Prime →
      e≤2^(Nat.log 2 e)+2^L → s₀≤Nat.log 2 e →
      2*bayWidth d+Nat.log 2 e+b≤e := by
  refine ⟨2^((5*(b+L)+472)/18),?_⟩
  intro e d bad ep near high
  exact quinoa_uniform bad ep near high (by omega)

theorem quinoa_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (res : padicValNat 2 n%2^((Nat.log 2 (padicValNat 2 n)+1)/2)≤2^L)
    (narrow : 5*(padicValNat 2 n-2*bayWidth d+L)+455<
      5*Nat.log 2 (padicValNat 2 n)+18*Nat.log 2 (Nat.log 2 (padicValNat 2 n))) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  exact narrow.not_ge (quinoa_half (d:=d) ⟨n,S,D,free,rfl,bad⟩ ep res)

#print axioms quinoa_uniform
#print axioms quinoa_eventually
#print axioms quinoa_height

end FiveSeedForest
