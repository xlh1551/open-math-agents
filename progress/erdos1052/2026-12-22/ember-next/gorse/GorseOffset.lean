import GorseSuffix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gorse_offset (bad : PoppyBad e d) (ep : e.Prime) (odd : A%2=1)
    (high : 5*A≤6*c) (low : c≤2^L) (precision : (Nat.log 2 e+1)/2≤a)
    (rep : A*e=T*2^a+c) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+455 := by
  apply gorse_prime bad ep odd high _ low
  rw [rep]
  exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_right (pow_dvd_pow 2 precision) _)

theorem gorse_eventually (L b : ℕ) :
    ∃ s₀ : ℕ, ∀ e d A c : ℕ, PoppyBad e d → e.Prime → A%2=1 →
      5*A≤6*c → c≤2^L → A*e ≡ c [MOD 2^((Nat.log 2 e+1)/2)] →
      s₀≤Nat.log 2 e → 2*bayWidth d+Nat.log 2 e+b≤e := by
  refine ⟨2^((5*(b+L)+472)/18),?_⟩
  intro e d A c bad ep odd high low res size
  have gain := gorse_prime bad ep odd high res low
  dsimp only at gain
  have step := Nat.le_log_of_pow_le (by decide : 1<2) size
  have sz : 0<2^((5*(b+L)+472)/18) := by positivity
  omega

#print axioms gorse_offset
#print axioms gorse_eventually

end FiveSeedForest
