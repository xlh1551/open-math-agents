import WahlenbergiaHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem whg_full (ok : WhgConclusion T U V k G K B e j h)
    (pp : p.Prime) (fac : e=p*r) (per : WhgPeriod p D L) (mb : m<2^(b+1))
    (db : D<2^(b+1)) (tb : t<2^(b+1)) (bb : 1≤b) (eq : 3*b+1+J=B)
    (branch : WhgBranch p r L m t (elmDistance e (2*j)) e j W J) (lim : W+7*b≤2*B+15) :
    4*h+Nat.log 2 e≤e+15 := by
  have est := ok.2 p W J ⟨r,D,L,m,t,b,pp,fac,per,mb,db,tb,bb,eq,branch⟩
  have hr : 1≤r ∧ r≤m*L+t := by
    rcases branch with ⟨shift,tt,_⟩|⟨shift,_,rp,_⟩ <;> omega
  have small := whg_small pp fac per hr.1 hr.2 mb tb
  omega

def WhgWindow (e j L r m t b : ℕ) : Prop :=
  let u := elmDistance e (2*j)
  (r=m*L+t ∧ 7≤t ∧ u+7*b≤219 ∧ 2*t+7*b≤1378 ∧
    (2*j≤e ∨ 2*(t+u)+7*b≤1378)) ∨
  (r+t=m*L ∧ 1≤t ∧ 1≤r ∧ u+2*t+7*b≤219)

theorem whg_window (ok : WhgConclusion 1177 256 716 128 768 180 102 e j h)
    (pp : p.Prime) (fac : e=p*r) (per : WhgPeriod p D L) (mb : m<2^(b+1))
    (db : D<2^(b+1)) (tb : t<2^(b+1)) (bb : 1≤b)
    (win : WhgWindow e j L r m t b) :
    4*h+Nat.log 2 e≤e+15 := by
  by_cases small : Nat.log 2 e≤1177
  · have width : elmDistance e (2*j)≤256 := by
      unfold WhgWindow at win
      dsimp only at win
      omega
    exact ok.1.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨small,width⟩))))))
  rcases win with ⟨shift,tt,ub,dt,side⟩|⟨shift,tt,rp,ub⟩
  · have lim := whg_small pp fac per (by omega) shift.le mb tb
    refine whg_full (J:=101-3*b) (W:=elmDistance e (2*j)) ok pp fac per mb db tb bb (by omega)
      (Or.inl ⟨shift,tt,?_,?_,?_,rfl⟩) (by omega)
    all_goals omega
  have lim := whg_small pp fac per rp (by omega : r≤m*L+t) mb tb
  exact whg_full (J:=101-3*b) (W:=elmDistance e (2*j)+2*t) ok pp fac per mb db tb bb (by omega)
    (Or.inr ⟨shift,tt,rp,by omega,rfl⟩) (by omega)

#print axioms whg_full
#print axioms whg_window

end FiveSeedForest
