import YamOne

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yam_upper_data (bad : PoppyBad e d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) u t m q) :
    Yam d (bayWidth d) (bayHeight d) m q ∧ 4≤m ∧ (q-2^(m-2))%2=1 := by
  have := H.high.split
  have := H.high.lt
  have := H.hu
  have := H.scale
  have side : e<2*bayWidth d := by omega
  have data := yam_data (C:=2^u) (u:=u) (m:=m) bad (Or.inr ⟨rfl,f,x,H.hu,H.high⟩) (by omega) H.top
  have ge : 4≤m := by
    have ql : 2^u+9≤q := by
      have eu : u=2*bayWidth d-e := by omega
      rw [eu] at H ⊢
      exact jon_gap bad side H
    have up : 0<2^u := by positivity
    by_contra! sm
    have := H.top.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show m≤3 by omega))
    omega
  have oq := H.high.oq
  have lo := data.low
  have even := dvd_pow_self 2 (show m-2≠0 by omega)
  exact ⟨data,ge,by omega⟩

theorem yam_upper (bad : PoppyBad e d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) u t m q) :
    2^(m-2)<(q-2^(m-2))^4 := by
  obtain ⟨data,mp,odd⟩ := yam_upper_data bad H
  have low := data.low
  have wp : 4≤2^(m-2) := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤m-2 by omega)
  by_cases one : q=2^(m-2)+1
  · exact False.elim (yam_one data wp one)
  exact yam_large data (Nat.add_sub_of_le low.le).symm odd (by omega)

#print axioms yam_upper_data
#print axioms yam_upper

end FiveSeedForest
