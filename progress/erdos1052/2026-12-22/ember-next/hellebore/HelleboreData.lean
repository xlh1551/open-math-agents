import HelleboreRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def hbSlack (e u g : ℕ) := (3*e+2*u)*g-2*u^2

theorem hb_data (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) :
    3≤g ∧ g≤Nat.log 2 e-12 ∧ 0<u ∧ u*g<hbSlack e u g ∧ u^2≤2*e*g ∧
    (2*g<u → e=2*bayWidth d+u ∧
      ∃ k q m J A C a b T, Sweetpea e d (bayWidth d) (bayHeight d) u g k q ∧
        HbTerminal u g q (bayWidth d/u) (bayWidth d%u) m J A C a b T) := by
  have keep := bad
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  have odd : Odd E := Nat.odd_iff.mpr (by have : E%6=1 := D.residue;omega)
  obtain ⟨_,_,sq,_,gp,top,_,upper,_⟩ := (gardenia_data D free).resolve_left fail.not_ge
  obtain ⟨_,_,quad,_⟩ := (iris_candidate D free).resolve_left fail.not_ge
  rw [←dist,←gap] at quad
  rw [←dist,←gap] at sq
  rw [←gap] at gp top
  rw [←dist,←gap] at upper
  have pos : 0<u := by
    have parity := Nat.odd_iff.mp odd
    unfold elmDistance at dist
    unfold E at parity
    omega
  have low : u*g<hbSlack (padicValNat 2 n) u g := by
    unfold hbSlack
    rw [show (3*padicValNat 2 n+2*u)*g=(3*padicValNat 2 n+u)*g+u*g by ring]
    omega
  have cap : u^2≤2*padicValNat 2 n*g := by
    exact sq.le.trans (Nat.mul_le_mul_right g (Nat.sub_le _ _))
  refine ⟨gp,top,pos,low,cap,fun large => ?_⟩
  have side : 2*bayWidth d≤E := by
    by_contra! h
    have := upper h
    omega
  obtain ⟨k,q,P⟩ := sweetpea_data keep side
  rw [show padicValNat 2 n-2*bayWidth d=u by unfold elmDistance at dist;unfold E at side;omega] at P
  rw [←gap] at P
  obtain ⟨m,J,A,C,a,b,T,term⟩ := hb_sweet P odd (lantana_near D free fail)
  exact ⟨P.lower.split,k,q,m,J,A,C,a,b,T,P,term⟩

#print axioms hb_data

end FiveSeedForest
