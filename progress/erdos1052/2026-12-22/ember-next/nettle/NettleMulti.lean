import NettleDelta

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nettle_quartic (H : NettleUpper e d f a c h q) (low : 3*a<e) :
    min e (4*a)+4*h<e+3*a+13 := by
  obtain ⟨δ,eq,pos,small,ht⟩ := nettle_delta H
  let t := min e (4*a)
  have t1 : t≤e := min_le_left _ _
  have t2 : t≤4*a := min_le_right _ _
  have short : 4*a-t<a := by unfold t;have := H.high;omega
  have bound := Nat.le_of_dvd (by positivity) (nettle_fourth H eq t1 t2)
  have half : 2*2^(4*a-t)≤2^a := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) short
  have lower : 2^a<2*(2^(e-t)*δ^4) := by omega
  have mid : a+4*h<1+(e-t)+4*(a+3) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    calc
      2^(a+4*h)=2^a*(2^h)^4 := by rw [pow_add,mul_comm 4 h,pow_mul]
      _ < 2*(2^(e-t)*δ^4)*(2^h)^4 :=
        Nat.mul_lt_mul_of_pos_right lower (by positivity)
      _ = (2*2^(e-t))*(δ*2^h)^4 := by rw [mul_pow];ring
      _ < (2*2^(e-t))*(2^(a+3))^4 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left small (by decide)) (by positivity)
      _ = 2^(1+(e-t)+4*(a+3)) := by
        rw [←pow_succ',←pow_mul,←pow_add];congr 1;omega
  change t+4*h<e+3*a+13
  omega

theorem nettle_high (H : NettleUpper e d f a c h q) (bd : 2^h<2*q) :
    13*h<3*e+40 := by
  have := nettle_power H bd
  have := H.split
  have := H.high
  by_cases le : e≤3*a
  · omega
  obtain ⟨δ,_,_,_,ht⟩ := nettle_delta H
  have := nettle_quartic H (by omega)
  omega

theorem nettle_multi (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (ht : F.cost m=h) (wd : F.width=c) (val : F.value=d)
    (H : NettleUpper e d f a c h q) (pm : p∈F.leaves) (ne : p≠m) :
    13*h<3*e+40 := by
  obtain ⟨Z,hit,size⟩ := nettle_pair F mm least ht wd val H pm ne
  have bd := nettle_minimum H hit size
  rcases le_total (c-a) h with lo|hi
  · rw [min_eq_left lo] at bd
    have := nettle_low H hit size bd
    have := H.high
    omega
  rw [min_eq_right hi] at bd
  exact nettle_high H bd

#print axioms nettle_quartic
#print axioms nettle_high
#print axioms nettle_multi

end FiveSeedForest
