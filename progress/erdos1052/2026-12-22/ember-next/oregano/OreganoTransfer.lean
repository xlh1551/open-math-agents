import OreganoScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_transfer (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 23≤p) (dv : p∣e)
    (sw : 4*Nat.log 2 p+5≤w) (gap : elmDistance e (2*F.width)+(e+4-4*F.cost m)+8≤2*w) :
    e≤(6+2*w)*tansyLift p := by
  by_contra! no
  have lp := (tansy_lift_low (by omega : 3≤p)).1
  have far := (Nat.mul_le_mul_left (6+2*w) (by omega : 100≤tansyLift p)).trans_lt no
  have single := tansy_single F mm least odd dvd (by omega)
  have dp := prime _ (nettle_path F mm single (nettle_value_large F mm least)).1
  have near := (nettle_interval F mm least rfl rfl rfl).2.2.2.2
  obtain ⟨n,len⟩ := odd.of_dvd_nat dv
  obtain ⟨v,idx⟩ := dv
  have high := tansy_large (by omega : 100*elmDistance e (2*F.width)<e)
    (by omega) idx (by omega) near
  have ou : elmDistance e (2*F.width)%2=1 := by
    have := Nat.odd_iff.mp odd
    unfold elmDistance
    omega
  have nh := oregano_log sw
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  exact no.not_ge (oregano_scale_index len idx (oregano_divisor H odd ou idx len dp high gap nh low))

theorem oregano_forest (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 23≤p) (dv : p∣e) :
    let G := e+4-4*F.cost m
    let u := elmDistance e (2*F.width)
    e≤max (8*Nat.log 2 p+16) (u+G+15)*tansyLift p := by
  intro G u
  let w := max (4*Nat.log 2 p+5) ((u+G+9)/2)
  have gap : u+G+8≤2*w := by unfold w;omega
  apply (oregano_transfer F mm least prime odd dvd low dv (le_max_left _ _) gap).trans
  apply Nat.mul_le_mul_right
  unfold w at *
  omega

#print axioms oregano_transfer
#print axioms oregano_forest

end FiveSeedForest
