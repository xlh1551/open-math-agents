import NicotianaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ostara_four (md : 2^k%15=1) : k%4=0 := by
  rw [nerine_cycle] at md
  have h := Nat.mod_lt k (by decide : 0<4)
  generalize k%4=t at h md ⊢
  interval_cases t <;> first | decide | norm_num at md

theorem ostara_distance (H : Nico x z T n k F b r) :
    ∃ y l, x+y=2^k ∧ 3≤y ∧ y%2=1 ∧ 2^(l-1)<y ∧ y<2^l ∧ l+4≤k ∧
      16*y≤2^k ∧ (k-l)%4=0 := by
  let y := 2^k-x
  have xm := H.xm
  have ox := H.ox
  have kp := H.kp
  have ok := H.ok
  have xt := H.top
  have eq : x+y=2^k := by unfold y;omega
  have dv := dvd_pow_self 2 (show k≠0 by omega)
  have oy : y%2=1 := by omega
  have yp : 3≤y := by
    by_contra! no
    have := ostara_four (by omega : 2^k%15=1)
    omega
  obtain ⟨l,lp,lo,hi⟩ := mallow_length (by omega : 1<y) oy
  have le : 16*y≤2^k := by have := H.lead;omega
  have sm : 2^(4+(l-1))<2^k := by rw [pow_add];omega
  have lk := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp sm
  have pl : 2^l=2^(l-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel lp]
  have pw : 2^k=2^(l-1)*2^(k-l+1) := by rw [←pow_add,show l-1+(k-l+1)=k by omega]
  have p : 0<2^(l-1) := by positivity
  have big := Nat.pow_le_pow_right (by decide : 0<2) (by omega : l≤k)
  have rem : 2^(l-1)*(2^(k-l+1)-2)=2^k-2^l := by rw [Nat.mul_sub,←pw,←pl]
  have cut : x/2^(l-1)=2^(k-l+1)-2 := by
    have low : 2^(k-l+1)-2≤x/2^(l-1) := by rw [Nat.le_div_iff_mul_le p,mul_comm,rem];omega
    have high : x/2^(l-1)<2^(k-l+1)-2+1 := by
      rw [Nat.div_lt_iff_lt_mul p,add_mul,one_mul,mul_comm (2^(k-l+1)-2),rem]
      omega
    omega
  have gap := H.gap
  have d := dvd_pow_self 2 (show k-l+1≠0 by omega)
  have md := H.hx.even (l-1) (by omega) (by omega)
  have ge : 2≤2^(k-l+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k-l+1)
  rw [cut,pow_succ] at md
  have h : 2^(k-l)%15=1 := by rw [pow_succ] at ge;omega
  exact ⟨y,l,eq,yp,oy,lo,hi,by omega,le,ostara_four h⟩

#print axioms ostara_four
#print axioms ostara_distance

end FiveSeedForest
