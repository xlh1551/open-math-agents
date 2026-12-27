import XanthorhizaHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xrh_full (ok : XrhConclusion T U V k G K B e j h) (upper : e<2*j)
    (pp : p.Prime) (fac : e=p*r) (per : XrhPeriod p L b J B)
    (mb : m<2^(b+1)) (tb : t<2^(b+1))
    (branch : XrhBranch r L m t (elmDistance e (2*j)) W) (lim : W+b≤2*J+17) :
    4*h+Nat.log 2 e≤e+15 := by
  have est := ok.2 p W J ⟨upper,r,L,m,t,b,pp,fac,mb,tb,per,branch⟩
  have small := xrh_log pp fac per mb tb branch
  omega

def XrhWindow (e j p r L m t b : ℕ) : Prop :=
  e<2*j ∧ m<2^(b+1) ∧ t<2^(b+1) ∧
    ∃ W : ℕ, XrhBranch r L m t (elmDistance e (2*j)) W ∧
    ((L=p-1 ∧ W+5*b≤219) ∨
     (∃ D : ℕ, WhgPeriod p D L ∧ D<2^(b+1) ∧ 1≤b ∧ W+7*b≤219))

theorem xrh_window (ok : XrhConclusion 1177 256 716 128 768 180 102 e j h)
    (pp : p.Prime) (fac : e=p*r) (win : XrhWindow e j p r L m t b) :
    4*h+Nat.log 2 e≤e+15 := by
  obtain ⟨up,mb,tb,W,branch,period⟩ := win
  rcases period with ⟨eq,lim⟩|⟨D,H,db,bb,lim⟩
  · exact xrh_full (J:=101-2*b) ok up pp fac (Or.inl ⟨eq,by omega⟩) mb tb branch (by omega)
  exact xrh_full (J:=101-3*b) ok up pp fac (Or.inr ⟨D,H,db,bb,by omega⟩) mb tb branch (by omega)

#print axioms xrh_full
#print axioms xrh_window

end FiveSeedForest
