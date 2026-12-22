import FreesiaFinite

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ} {r : ℤ}

theorem freesia_gap (bad : PoppyBad e d) (res : (2:ℤ)^(e/2) ≡ r [ZMOD e])
    (sm : |r|≤180) : 2*bayWidth d+Nat.log 2 e≤e := by
  by_contra! near
  rcases lt_trichotomy e (2*bayWidth d) with upper|eq|lower
  · exact (elder_upper bad upper res).1.not_ge sm
  · obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    have : padicValNat 2 n%6=1 := D.residue
    omega
  obtain ⟨v,q,H⟩ := freesia_data bad lower near res sm
  exact freesia_false H

theorem freesia_height (D : Data n S) (free : CamelliaFree n S d)
    (res : (2:ℤ)^(padicValNat 2 n/2) ≡ r [ZMOD padicValNat 2 n])
    (sm : |r|≤180) (near : padicValNat 2 n<2*bayWidth d+Nat.log 2 (padicValNat 2 n)) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact near.not_ge (freesia_gap ⟨n,S,D,free,rfl,fail⟩ res sm)

theorem freesia_euler (bad : PoppyBad e d)
    (sign : 2^(e/2) ≡ 1 [MOD e] ∨ 2^(e/2)+1 ≡ 0 [MOD e]) :
    2*bayWidth d+Nat.log 2 e≤e := by
  rcases sign with pos|neg
  · have hit := Int.natCast_modEq_iff.mpr pos
    push_cast at hit
    exact freesia_gap bad hit (by decide)
  have hit := Int.natCast_modEq_iff.mpr neg
  push_cast at hit
  apply freesia_gap bad (r := -1) _ (by decide)
  apply Int.ModEq.add_right_cancel' 1
  simpa only [neg_add_cancel] using hit

#print axioms freesia_gap
#print axioms freesia_height
#print axioms freesia_euler

end FiveSeedForest
