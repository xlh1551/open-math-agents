import PeonyGain

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem peony_log (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1)
    (width : 8*F.width≤3*e) :
    36*F.cost m+2*Nat.log 2 e<9*e+120 := by
  have odd := oleander_odd F mm least ep dvd
  have ne : ¬3∣F.value := by have := nettle_value_three F;omega
  obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le (by omega : 2*F.width≤e)
  obtain ⟨q,H⟩ := peony_lower F mm least dvd split
  exact peony_three_eighths H ep odd ne width (Nat.pow_log_le_self 2 ep.ne_zero)

theorem peony_alternative (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1) :
    36*F.cost m+2*Nat.log 2 e<9*e+120 ∨
    (F.leaves={m} ∧ 3*e<8*F.width ∧ 2*F.width<e ∧
      ∃u q,PeonyLower e F.value F.width (F.cost m) u q ∧
        2*q≤2^u ∧ e≤4*2^u+q+4) := by
  have odd := oleander_odd F mm least ep dvd
  by_cases width : 8*F.width≤3*e
  · exact Or.inl (peony_log F mm least ep dvd width)
  by_cases wide : e<2*F.width
  · have := oleander_height F mm least ep dvd wide
    have lr : 1≤Nat.log 2 e := Nat.le_log_of_pow_le (by decide : 1<2) ep.one_lt
    left
    omega
  have le : 2*F.width<e := by have := Nat.odd_iff.mp odd;omega
  by_cases small : 4*F.cost m+Nat.log 2 e≤e+15
  · left
    by_cases big : 8≤e
    · have lr : 3≤Nat.log 2 e := Nat.le_log_of_pow_le (by decide : 1<2) big
      omega
    obtain ⟨_,ha,_⟩ := nettle_interval F mm least rfl rfl rfl
    have := nettle_log (Nat.log 2 e)
    have := Nat.pow_log_le_self 2 ep.ne_zero
    omega
  obtain ⟨single,rest⟩ := peony_exception F mm least ep dvd (by omega)
  exact Or.inr ⟨single,by omega,le,rest⟩

#print axioms peony_log
#print axioms peony_alternative

end FiveSeedForest
