import VallisneriaLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def VlsWindow (e j p r m t b : ℕ) : Prop :=
  let u := elmDistance e (2*j)
  (r=m*(p-1)+t ∧ 7≤t ∧ u+5*b≤219 ∧ 2*t+5*b≤1378 ∧
    (2*j≤e ∨ 2*(t+u)+5*b≤1378)) ∨
  (r+t=m*(p-1) ∧ 1≤t ∧ 1≤r ∧ u+2*t+5*b≤219)

theorem vls_window (ok : VlsConclusion 1177 256 716 128 768 180 102 e j h)
    (pp : p.Prime) (fac : e=p*r) (mb : m<2^(b+1)) (tb : t<2^(b+1))
    (win : VlsWindow e j p r m t b) :
    4*h+Nat.log 2 e≤e+15 := by
  by_cases small : Nat.log 2 e≤1177
  · have width : elmDistance e (2*j)≤256 := by
      unfold VlsWindow at win
      dsimp only at win
      omega
    exact ok.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨small,width⟩))))))
  rcases win with ⟨shift,tt,ub,dt,side⟩|⟨shift,tt,rp,ub⟩
  · have lim := uro_shift_small pp fac shift tt mb tb
    refine vls_full (L:=101-2*b) (W:=elmDistance e (2*j)) ok pp fac mb tb (by omega)
      (Or.inl ⟨shift,tt,?_,?_,?_,rfl⟩) (by omega)
    all_goals omega
  have lim := vls_small pp fac shift rp mb
  exact vls_full (L:=101-2*b) (W:=elmDistance e (2*j)+2*t) ok pp fac mb tb (by omega)
    (Or.inr ⟨shift,tt,rp,by omega,rfl⟩) (by omega)

#print axioms vls_window

end FiveSeedForest
