import TiliaFamily

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P W : ℕ}

structure Urena (D X w q P M E : ℕ) : Prop where
  xp : 0<X
  pp : 0<P
  ep : 0<E
  hi : D<2*X
  ax : M*X^2=P*2^w
  id : P*q=M*D^2+E
  tiny : 2^(w+6)*E<P

theorem urena_data (bad : PoppyBad e d)
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (scale : 2*m+4*bayHeight d=e+u+4) (wm : m=w+2) (upper : q<2^m) :
    ∃ M E, Urena (2^bayWidth d-d) (2^(bayWidth d-bayHeight d)) w q (2^bayWidth d) M E := by
  have eq : u=elmDistance e (2*bayWidth d) := by
    rcases side with ⟨_,H⟩|⟨_,f,x,hu,H⟩
    · have := H.split;unfold elmDistance;omega
    have := H.split;have := H.lt;unfold elmDistance;omega
  obtain ⟨_,room,_,len⟩ := waterlily_room bad (m:=m) (by omega)
  obtain ⟨cpos,high,hj,below,_,M,_,ax,id⟩ := lantana_balance side (k:=w) (by omega)
  have small : C≤2^(bayWidth d-bayHeight d) := by
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact Nat.one_le_pow _ _ (by decide)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,_,_,_,eight,_,_⟩ := dill_data D free fail
  have hi := fern_strict high hj below eight (lantana_near D free fail)
  rw [pow_succ'] at hi
  have err := waterlily_error small hi upper room hj (by omega : w+3≤2*m+3)
  rw [←pow_mul] at err
  exact ⟨M,C+q*(2^bayWidth d-d),by positivity,by positivity,by omega,hi,ax,id,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : w+6≤(w+3)*2))) err⟩

#print axioms urena_data

end FiveSeedForest
