import LaurelCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def LaurelSample (M q e c : ℕ) : Prop :=
  100*M<e ∧ ∃u z : ℕ,u<M ∧ 2*c=e+u ∧ Odd z ∧ 2^c≤z^2 ∧
    z^2+4*2^u=4*2^c*q+q^2

theorem laurel_ordered (size : 3≤M) (cap : q≤M) (left : LaurelSample M q e c)
    (right : LaurelSample M q E C) (parity : c%2=C%2) (le : c≤C)
    (close : E≤e+50*M) : e=E := by
  obtain ⟨lo,u,x,sm,eq,_,low,first⟩ := left
  obtain ⟨_,v,y,sm',eq',odd,_,second⟩ := right
  let k := (C-c)/2
  have cc : C=c+2*k := by unfold k;omega
  rw [cc] at second
  obtain ⟨zero,uv⟩ := laurel_collision size cap sm sm' low odd (by omega) first second
  omega

noncomputable def laurelFiber (M q a b : ℕ) : Finset ℕ :=
  (range (200*M+1)).filter fun e => (if e≤150*M then 0 else 1)=a ∧
    ∃c : ℕ,c%2=b ∧ LaurelSample M q e c

theorem laurel_fiber (size : 3≤M) (cap : q≤M) (a b : ℕ) :
    (laurelFiber M q a b).card≤1 := by
  apply card_le_one.mpr
  intro e he E hE
  obtain ⟨hi,fl,c,hc,left⟩ := mem_filter.mp he
  obtain ⟨hi',fl',C,hC,right⟩ := mem_filter.mp hE
  have := mem_range.mp hi
  have := mem_range.mp hi'
  have l := left.1
  have r := right.1
  have close : E≤e+50*M ∧ e≤E+50*M := by split_ifs at fl fl' <;> omega
  rcases le_total c C with le|le
  · exact laurel_ordered size cap left right (hc.trans hC.symm) le close.1
  exact (laurel_ordered size cap right left (hC.trans hc.symm) le close.2).symm

#print axioms laurel_ordered
#print axioms laurel_fiber

end FiveSeedForest
