import BorageOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem borage_x (H : Aconite D Y p w u v t n z) :
    ∃ X, D=2^v*X ∧ Ivy X ∧ X+2^(u-v) ≡ t [MOD 2^u] := by
  have vu := borage_order H
  have vp := H.vp
  have dv := borage_divisor H
  rw [min_eq_right vu.le] at dv
  obtain ⟨X,eq⟩ := dv
  have un := aconite_width H
  have room := H.room
  have r := borage_expand H (r:=v+u) (by omega) (by omega)
  have z1 : 2^(v+u)∣(2^u)^2 := by rw [←pow_mul];exact pow_dvd_pow 2 (by omega)
  have z2 : 2^(v+u)∣2^u*2^v*t := by
    rw [←pow_add,add_comm u v]
    exact dvd_mul_right _ _
  have drop := Nat.ModEq.add_right_cancel (z1.modEq_zero_nat.trans z2.zero_modEq_nat) r
  refine ⟨X,eq,borage_shift H.legal (by omega) eq,?_⟩
  apply Nat.ModEq.mul_left_cancel' (by positivity : 2^v≠0)
  rw [mul_add,←eq,←pow_add,←pow_add,Nat.add_sub_of_le vu.le]
  exact drop

theorem borage_k (H : Aconite D Y p w u v t n z)
    (shape : t+1=2^k*c) (co : c%2=1) :
    3≤k ∧ v+k≤n := by
  have vp := H.vp
  have tail := H.tail
  have cp : 0<c := by omega
  have three : 3≤k := by
    by_contra! small
    interval_cases k <;> norm_num at shape <;> omega
  have vt : 2^k≤t+1 := shape.symm ▸ Nat.le_mul_of_pos_right _ cp
  have lo : 2^(k-1)≤t := by
    have pw : 2^k=2^(k-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    have pos : 0<2^(k-1) := by positivity
    omega
  have vln := Nat.mul_le_mul_left (2^v) lo
  rw [←pow_add] at vln
  have val := H.form
  have hi := H.hi
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (show 2^(v+(k-1))<2^n by omega)
  exact ⟨three,by omega⟩

#print axioms borage_x
#print axioms borage_k

end FiveSeedForest
