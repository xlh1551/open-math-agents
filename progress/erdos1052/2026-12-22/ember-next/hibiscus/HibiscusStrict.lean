import HibiscusExtra

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_strict (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1) (hi : e<2*F.width) :
    4*F.cost m+1≤e := by
  have proper : F.value<2^e+1 := by
    have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    have := nettle_value_three F
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  have oe := Nat.odd_iff.mp odd
  have height := fern_forest F mm least odd dvd
  by_contra! no
  have ht : e+1=4*F.cost m := by omega
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper hi
  have near := ulex_cap F mm least
  have oh := (nettle_leaf F (nettle_least F mm least)).2.2
  have large : 10≤F.cost m := by
    by_contra! small
    exact hibiscus_tiny_edge H oh (by omega) ht (nettle_value_three F) near
  by_cases single : ∀p∈F.leaves,p=m
  · have := gardenia_side F mm least odd dvd single (by omega) ht
    omega
  push Not at single
  obtain ⟨p,pm,ne⟩ := single
  have width := hibiscus_extra F mm least dvd ht pm ne
  obtain ⟨_,ha,_⟩ := hibiscus_delta H near
  obtain ⟨Z,hit,size⟩ := nettle_pair F mm least rfl rfl rfl H pm ne
  have short := nettle_minimum H hit size
  have split := H.split
  have lt := H.lt
  have bd := hibiscus_upper F mm least odd dvd hi
  dsimp only at bd
  rw [show elmDistance e (2*F.width)=F.width-a by unfold elmDistance;omega] at bd
  have sharp : min (F.width-a) (F.cost m)+2*F.cost m≤F.width+3 := by
    by_cases small : F.width-a≤F.cost m
    · have pair : q*(2^F.cost m)^2<8*2^F.width := by
        have below := H.below
        have s := sage_cap F mm least
        have dlarge : 11*2^F.width≤12*F.value := by
          have := Nat.mul_le_mul_left (3*(2^F.width-F.value))
            (Nat.pow_le_pow_right (by decide : 0<2) (show 5≤F.cost m by omega))
          omega
        have bl : 8*2^(F.width-a)≤2^F.width := by
          rw [show (8:ℕ)=2^3 by decide,←pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have dl : 4*2^F.width≤(2^F.width-F.value)^2 := by
          apply le_trans _ (Nat.pow_le_pow_left H.low 2)
          rw [show (4:ℕ)=2^2 by decide,←pow_add,←pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact (sage_qcap s H.first dlarge bl dl below).2
      have cut : 2^(min (F.width-a) (F.cost m)+2*F.cost m)<2^(F.width+4) := by
        rw [pow_add,mul_comm 2 (F.cost m),pow_mul,pow_add 2 F.width]
        have := Nat.mul_lt_mul_of_pos_right short (by positivity : 0<(2^F.cost m)^2)
        nlinarith only [pair,this]
      have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cut
      omega
    rw [min_eq_right (by omega : F.cost m≤F.width-a)] at short ⊢
    have := hibiscus_pair H (sage_cap F mm least) (by omega) ha (by omega) short
    omega
  exact hibiscus_impossible large ht (by omega) (by omega) split sharp bd

#print axioms hibiscus_strict

end FiveSeedForest
