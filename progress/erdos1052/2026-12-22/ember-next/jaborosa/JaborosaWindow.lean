import JaborosaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jb_large (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (near : (4*e+u)*g≤3*u^2) : 3*g<u := by
  obtain ⟨gp,_,_,_⟩ := hb_data bad dist gap
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have close := ((iris_candidate D free).resolve_left fail.not_ge).2.1
  rw [←dist] at close
  by_contra! low
  have cmp : 9*u<4*padicValNat 2 n+u := by omega
  nlinarith only [near,Nat.mul_le_mul_left u low,Nat.mul_lt_mul_of_pos_right cmp (by omega : 0<g)]

theorem jb_odd (P : Sweetpea e d j h u g k q) : Odd q := by
  have H := P.lower
  have lt := H.below
  exact acacia_odd (f:=d) (a:=j) (by
    rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega]
    exact H.first) P.odd.pos

theorem jb_window (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (near : (4*e+u)*g≤3*u^2)
    (cut : w=bayWidth d%u) (mid : u≤4*min w (u-w)) :
    u≤3*min w (u-w)+2 ∧
    ∃ k q J A C a b T, Sweetpea e d (bayWidth d) (bayHeight d) u g k q ∧
      HbTerminal u g q (bayWidth d/u) w (min w (u-w)) J A C a b T ∧ (T*a^2)%15=1 := by
  have large := jb_large bad dist gap near
  obtain ⟨gp,_,_,_,_,more⟩ := hb_data bad dist gap
  obtain ⟨split,k,q,m,J,A,C,a,b,T,P,H⟩ := more (by omega)
  rw [←cut] at H
  have eq : min w (u-w)=m := by
    have := H.half
    rcases H.side with ⟨h,_⟩|⟨h,_⟩ <;> omega
  rw [eq] at mid ⊢
  have form : e=2*(bayWidth d/u*u+w)+u := by
    rw [cut,mul_comm (bayWidth d/u),add_comm _ (bayWidth d%u),Nat.mod_add_div]
    exact split
  obtain ⟨close,res⟩ := jb_phase H form (by omega) near mid (by omega) P.legal
    (by have := P.lower.big;omega) (jb_odd P) (iris_inverse P.lower)
  exact ⟨close,k,q,J,A,C,a,b,T,P,H,res⟩

#print axioms jb_large
#print axioms jb_odd
#print axioms jb_window

end FiveSeedForest
