import WoodruffPoly

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def WoodruffAdmissible (F : NettleForest) (e p : ℕ) : Prop :=
  VervainAdmissible F e p ∨
    ∃ M : ℕ, 0<M ∧ (M≤e^8 ∨ ∃ l : ℕ, M≤2^l ∧ 16*l^2≤e) ∧ WoodruffSide e F.value p M

theorem woodruff_bound (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e) (adm : WoodruffAdmissible F e p) :
    e<tansyCoeff p*(e+4-4*F.cost m) := by
  rcases adm with old|⟨M,mp,cap,side⟩
  · exact vervain_bound F mm least odd dvd low dv old
  apply woodruff_conditional F mm least odd dvd low dv mp side
  intro big
  exact cap.elim (woodruff_poly low big) id

theorem woodruff_factor (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (gt : 1<p) (dv : p∣e) (adm : WoodruffAdmissible F e p)
    (big : 256≤a) (le : p≤a) :
    e<256*a^4*(e+4-4*F.cost m) := by
  have low : 3≤p := by have := Nat.odd_iff.mp (odd.of_dvd_nat dv);omega
  exact (woodruff_bound F mm least odd dvd low dv adm).trans_le
    (Nat.mul_le_mul_right _ (tansy_coefficient big le))

#print axioms woodruff_bound
#print axioms woodruff_factor

end FiveSeedForest
