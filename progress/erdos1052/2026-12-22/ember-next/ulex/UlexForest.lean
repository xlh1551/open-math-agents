import UlexLow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable (F : NettleForest)

theorem ulex_bound (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (side : Odd e ∨ 2*F.width≤e) (dvd : F.value∣2^e+1) :
    elmDistance e (2*F.width)^2<(2*e-elmDistance e (2*F.width))*(e+6-4*F.cost m) := by
  obtain ⟨hp,_,low,_,_⟩ := nettle_interval F mm least rfl rfl rfl
  have res := nettle_value_three F
  have lt : F.value<2^F.width := by have := (show 0<2^(F.width-F.cost m) by positivity);omega
  have proper : F.value<2^e+1 := by
    rcases side with odd|lo
    · have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
      exact lt_of_le_of_ne (Nat.le_of_dvd (by positivity) dvd) (fun eq => by omega)
    have := Nat.pow_le_pow_right (by decide : 0<2) (show F.width≤e by omega)
    omega
  by_cases single : ∀p∈F.leaves,p=m
  · exact ulex_path side res (nettle_value_large F mm least) dvd proper hp lt
      (sage_single F mm least single)
  push Not at single
  obtain ⟨p,pm,ne⟩ := single
  have wide := sage_wide F mm least pm ne
  by_cases lower : 2*F.width≤e
  · have dist : elmDistance e (2*F.width)=e-2*F.width := by unfold elmDistance;omega
    rw [dist,sq]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper (by omega)
  have odd := side.resolve_right lower
  rw [show elmDistance e (2*F.width)=F.width-a by have := H.split;unfold elmDistance;omega]
  by_cases high : 5≤F.cost m
  · exact ulex_high odd res H (sage_cap F mm least) high wide
  obtain ⟨i,hi⟩ := (nettle_leaf F (nettle_least F mm least)).2.2
  exact ulex_low H (ulex_cap F mm least) (by omega) wide

theorem ulex_height (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (side : Odd e ∨ 2*F.width≤e) (dvd : F.value∣2^e+1) :
    elmDistance e (2*F.width)^2 + (2*e-elmDistance e (2*F.width))*(4*F.cost m) <
      (2*e-elmDistance e (2*F.width))*(e+6) := by
  have := ulex_bound F mm least side dvd
  rw [Nat.mul_sub] at this
  omega

#print axioms ulex_bound
#print axioms ulex_height

end FiveSeedForest
