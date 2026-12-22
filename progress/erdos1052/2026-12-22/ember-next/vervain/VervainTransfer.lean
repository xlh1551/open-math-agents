import VervainDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vervain_transfer (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e) (adm : VervainAdmissible F e p)
    (sw : Nat.log 2 p≤w) (gap : e+4-4*F.cost m+8≤w)
    (uw : elmDistance e (2*F.width)≤w) :
    e≤(10+4*w)*tansyLift p := by
  by_contra! no
  have far := (tansy_hundred low w).trans_lt no
  have single := tansy_single F mm least odd dvd (by omega)
  have near := (nettle_interval F mm least rfl rfl rfl).2.2.2.2
  obtain ⟨n,len⟩ := odd.of_dvd_nat dv
  obtain ⟨v,idx⟩ := dv
  have high := tansy_large (by omega : 100*elmDistance e (2*F.width)<e)
    (by omega) idx low near
  have side : VervainSide e F.value p := by
    have pr : F.value.Prime ∨ VervainSide e F.value p := by
      rcases adm with all|other
      · exact Or.inl (all _ (nettle_path F mm single (nettle_value_large F mm least)).1)
      exact other
    rcases pr with dp|yes
    · apply vervain_coprime idx ⟨n,len⟩ dvd
      exact (dp.coprime_iff_not_dvd.mpr (fun hit =>
        high.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hit))).symm
    exact yes
  have ou : elmDistance e (2*F.width)%2=1 := by
    have := Nat.odd_iff.mp odd
    unfold elmDistance
    omega
  have nh := tansy_room sw
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  exact no.not_ge (tansy_scale len idx (vervain_divisor H odd ou idx len side uw gap nh low))

#print axioms vervain_transfer

end FiveSeedForest
