import WaterlilyError

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Waterlily (d j h m q : ℕ) : Prop where
  legal : Ivy (d-1)
  phase : h%4=1
  high : 2≤m
  low : 2^(m-2)<q
  upper : q<2^m
  read : ∀ v L : ℕ, v≤2*m+3 → L^2*2^(m-2)<(2^v)^2*q →
    (2^v)^2*q<(L+1)^2*2^(m-2) → (d-1)/2^(j-h-v)+L+1=2^h*2^v

theorem waterlily_data (bad : PoppyBad e d)
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (scale : 2*m+4*bayHeight d=e+u+4) (upper : q<2^m) :
    Waterlily d (bayWidth d) (bayHeight d) m q := by
  have eq : u=elmDistance e (2*bayWidth d) := by
    rcases side with ⟨_,H⟩|⟨_,f,x,hu,H⟩
    · have := H.split;unfold elmDistance;omega
    have := H.split;have := H.lt;unfold elmDistance;omega
  obtain ⟨mp,room,time,len⟩ := waterlily_room bad (m:=m) (by omega)
  obtain ⟨cpos,high,hj,below,low,M,_,ax,id⟩ := lantana_balance side (k:=m-2) (by omega)
  have pos : 2^(m-2)<q := by
    have le := Nat.mul_le_mul_left M (Nat.pow_le_pow_left low 2)
    rw [ax] at le
    apply Nat.lt_of_mul_lt_mul_left (a:=2^bayWidth d)
    omega
  have small : C≤2^(bayWidth d-bayHeight d) := by
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact Nat.one_le_pow _ _ (by decide)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,_,_,_,eight,legal,_⟩ := dill_data D free fail
  have hi := fern_strict high hj below eight (lantana_near D free fail)
  rw [pow_succ'] at hi
  refine ⟨legal,jasmine_height D free fail,mp,pos,upper,?_⟩
  intro v L vt lo up
  have err := waterlily_error small hi upper room hj vt
  have cut := waterlily_locate (by positivity) ax id err lo up
  exact waterlily_prefix hj (Nat.add_sub_of_le below.le) (vt.trans time) cut.1 cut.2

#print axioms waterlily_data

end FiveSeedForest
