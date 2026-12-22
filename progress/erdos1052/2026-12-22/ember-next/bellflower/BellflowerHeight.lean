import BellflowerBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ} {R : ℤ}

theorem bell_log (bad : PoppyBad e d) (lower : 2*bayWidth d < e)
    (edge : e ≤ 2*bayWidth d+Nat.log 2 e) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e])
    (size : |R|≤2^L) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    u ≤ 2*L+9 ∧ u+g ≤ 4*L+22 := by
  intro u g
  obtain ⟨one,two⟩ := bell_bound bad lower edge res
  have cap : R.natAbs ≤ 2^L := by
    rw [←Int.natCast_natAbs] at size
    exact_mod_cast size
  have a : 2^u < 2^(10+L*2) := by
    rw [pow_add,pow_mul]
    exact one.trans_le (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left cap 2))
  have b : 2^(u+g) < 2^(23+L*4) := by
    rw [pow_add (2:ℕ) 23,pow_mul]
    exact two.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 4))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp a
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp b
  omega

theorem bell_height (D : Data n S) (free : CamelliaFree n S d)
    (res : (2:ℤ)^(padicValNat 2 n/2) ≡ R [ZMOD padicValNat 2 n]) (size : |R|≤2^L) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let s := Nat.log 2 e
    2*j < e → e ≤ 2*j+s → (2*L+9 < e-2*j ∨ 4*L+22 < e-2*j+(e+4-4*h)) →
      4*h+s ≤ e+15 := by
  intro e j h s lower edge high
  by_contra! fail
  have hit := bell_log ⟨n,S,D,free,rfl,fail⟩ lower edge res size
  unfold e j h s at *
  omega

#print axioms bell_log
#print axioms bell_height

end FiveSeedForest
