import UlexFifth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ulex_high (odd : Odd e) (res : d%3=1) (H : NettleUpper e d f a c h q)
    (near : 3*(2^c-d)*2^h<8*2^c) (high : 5≤h) (wide : 2*h+2≤c) :
    (c-a)^2<(2*e-(c-a))*(e+6-4*h) := by
  obtain ⟨δ,eq,pos,_,ha⟩ := nettle_delta H
  have lt := H.lt
  have below := H.below
  have low := H.low
  have large : 11*2^c≤12*d := by
    have := Nat.mul_le_mul_left (3*(2^c-d)) (show 32≤2^h from Nat.pow_le_pow_right (by decide : 0<2) high)
    omega
  have bl : 8*2^(c-a)≤2^c := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have dl : 4*2^c≤(2^c-d)^2 := by
    apply le_trans _ (Nat.pow_le_pow_left low 2)
    rw [show (4:ℕ)=2^2 by decide,←pow_add,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨big,cap⟩ := sage_qcap near H.first large bl dl below
  have rel : d*δ=2^a*(2^c-d)+1 := by
    have df := H.df
    rw [H.split,pow_add,eq,mul_add,mul_comm d (2^a)] at df
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (2^a) below.le
    omega
  have md : 3≤2^a*(2^c-d) := by
    have ma : 8≤2^a := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤a by omega)
    have := Nat.le_mul_of_pos_right (2^a) (Nat.sub_pos_of_lt below)
    omega
  have db := sage_delta near large rel md
  have small : q*2^(2*(h-1))<2^(c+1) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^2))
    rw [mul_assoc,←pow_add,←pow_add,show 2*(h-1)+2=h*2 by omega,pow_mul,
      show c+1+2=3+c by omega,pow_add 2 3 c]
    exact cap
  have delta : elmDistance f (2^a)*2^(h-1)<2^(a+1) := by
    rw [show elmDistance f (2^a)=δ by unfold elmDistance;omega]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^1))
    rw [mul_assoc,←pow_add,←pow_add,show h-1+1=h by omega,
      show a+1+1=2+a by omega,pow_add 2 2 a]
    exact db
  rw [show e+6-4*h=e+2-4*(h-1) by omega]
  rcases thyme_main big H.split lt H.second small delta with ok|⟨he,hf⟩
  · exact ok
  have split := H.split
  exact False.elim (ulex_fifth (Or.inl odd) res below ⟨a,by omega,by omega,
    Or.inr ⟨by omega,by rw [←hf,H.df]⟩⟩)

#print axioms ulex_high

end FiveSeedForest
