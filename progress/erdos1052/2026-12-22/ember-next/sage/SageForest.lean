import SagePath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable (F : NettleForest)

theorem sage_geometric (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (side : Odd e ∨ 2*F.width≤e) (dvd : F.value∣2^e+1) :
    (2*F.cost m-3)^2<F.width*(e-F.width) := by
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
  · exact sage_path side res (nettle_value_large F mm least) dvd proper hp lt
      (sage_single F mm least single)
  push Not at single
  obtain ⟨p,pm,ne⟩ := single
  have wide := sage_wide F mm least pm ne
  by_cases lower : 2*F.width≤e
  · rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper (by omega)
  have odd := side.resolve_right lower
  rw [show e-F.width=a by have := H.split;omega,mul_comm F.width]
  by_cases high : 5≤F.cost m
  · exact sage_high H (sage_cap F mm least) high wide
  obtain ⟨i,hi⟩ := (nettle_leaf F (nettle_least F mm least)).2.2
  exact sage_low H odd res (by omega) wide

theorem sage_height (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (side : Odd e ∨ 2*F.width≤e) (dvd : F.value∣2^e+1) :
    elmDistance e (2*F.width)^2+8*e*F.cost m<2*e*(e+6) := by
  have th := sage_geometric F mm least side dvd
  have le : F.width≤e := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le,mul_zero] at th
    omega
  have hp := (nettle_interval F mm least rfl rfl rfl).1
  rw [show 2*F.cost m-3=2*(F.cost m-1)-1 by omega] at th
  have bd := rose_from_geometry le (by omega) th
  have id := congrArg (fun v : ℕ => 8*e*v) (Nat.sub_add_cancel (by omega : 1≤F.cost m))
  nlinarith only [bd,id]

#print axioms sage_geometric
#print axioms sage_height

end FiveSeedForest
