import TansyTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tansy_upper (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e)
    (hi : e<2*F.width) (sw : Nat.log 2 p≤w) (gap : e+4-4*F.cost m+8≤w) :
    e≤(10+4*w)*tansyLift p := by
  by_contra! no
  have far := (tansy_hundred low w).trans_lt no
  have single := tansy_single F mm least odd dvd (by omega)
  have small := (gardenia_wide F mm least odd dvd single hi).1
  exact no.not_ge (tansy_transfer F mm least prime odd dvd low dv sw gap (by omega))

/-- On the upper side the distance term may be omitted altogether. -/
theorem tansy_side (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e)
    (sw : Nat.log 2 p≤w) (gap : e+4-4*F.cost m+8≤w) :
    e≤(10+4*w)*tansyLift p ∨
    (2*F.width≤e ∧ w<elmDistance e (2*F.width) ∧
      e≤(10+4*elmDistance e (2*F.width))*tansyLift p) := by
  rcases le_or_gt (2*F.width) e with lo|hi
  · rcases le_or_gt (elmDistance e (2*F.width)) w with le|gt
    · exact Or.inl (tansy_transfer F mm least prime odd dvd low dv sw gap le)
    exact Or.inr ⟨lo,gt,tansy_transfer F mm least prime odd dvd low dv
      (sw.trans gt.le) (gap.trans gt.le) le_rfl⟩
  exact Or.inl (tansy_upper F mm least prime odd dvd low dv hi sw gap)

theorem tansy_forest (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e) :
    let G := e+4-4*F.cost m
    let u := elmDistance e (2*F.width)
    let w := max (max 16 (Nat.log 2 p)) (G+8)
    e≤tansyRate p*p^2*max w u ∧
    (e<2*F.width → e≤tansyRate p*p^2*w) := by
  intro G u w
  obtain ⟨n,len⟩ := odd.of_dvd_nat dv
  have big : 16≤w := by unfold w;omega
  have sw : Nat.log 2 p≤w := by unfold w;omega
  have gap : e+4-4*F.cost m+8≤w := le_max_right _ _
  constructor
  · have left := le_max_left w u
    exact (tansy_transfer F mm least prime odd dvd low dv (sw.trans left)
      (gap.trans left) (le_max_right _ _)).trans (tansy_rate len low (big.trans left))
  intro hi
  exact (tansy_upper F mm least prime odd dvd low dv hi sw gap).trans (tansy_rate len low big)

#print axioms tansy_upper
#print axioms tansy_side
#print axioms tansy_forest

end FiveSeedForest
