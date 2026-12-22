import CalendulaScaled

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ} {R : ℤ}

theorem calendula_far (bad : PoppyBad e d) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e])
    (large : 2*bayWidth d+29 ≤ e) (edge : e ≤ 2*bayWidth d+Nat.log 2 e)
    (k : ℕ) (room : 2*k+29 ≤ e-2*bayWidth d) :
    R < -993*2^k ∨ 2195*2^k < R := by
  have low : (16384:ℤ)*2^k ≤ 2^((e-2*bayWidth d)/2) := by
    rw [show (16384:ℤ)=2^14 by decide,←pow_add]
    exact crocus_pow (by omega)
  have := calendula_scaled bad res large edge
  omega

theorem calendula_failure (bad : PoppyBad e d) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e])
    (lo : -993 ≤ R) (hi : R ≤ 2195) (edge : e ≤ 2*bayWidth d+Nat.log 2 e) :
    2^39 ≤ e ∧ 27 ≤ e+4-4*bayHeight d ∧ e ≤ 2*bayWidth d+28 := by
  have near : e ≤ 2*bayWidth d+28 := by
    by_contra! large
    have hit := calendula_far bad res large edge 0 (by omega)
    norm_num at hit
    omega
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have g := dill_gap D free fail
  have p := dill_failure D free fail
  omega

theorem calendula_height (D : Data n S) (free : CamelliaFree n S d)
    (res : (2:ℤ)^(padicValNat 2 n/2) ≡ R [ZMOD padicValNat 2 n])
    (lo : -993 ≤ R) (hi : R ≤ 2195) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    e ≤ 2*j+Nat.log 2 e → (e < 2^39 ∨ e+4-4*h < 27 ∨ 2*j+29 ≤ e) →
      4*h+Nat.log 2 e ≤ e+15 := by
  intro e j h edge range
  by_contra! fail
  have := calendula_failure ⟨n,S,D,free,rfl,fail⟩ res lo hi edge
  unfold e j h at *
  omega

#print axioms calendula_far
#print axioms calendula_failure
#print axioms calendula_height

end FiveSeedForest
