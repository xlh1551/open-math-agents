import YellowbellsHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ybl_full (ok : YblConclusion T U V k G K B e j h) (low : 2*j≤e)
    (pp : p.Prime) (fac : e=p*r) (per : XrhPeriod p L b J B)
    (mb : m<2^(b+1)) (tb : t<2^(b+1)) (shift : r=m*L+t) (tt : 1≤t) (cap : t≤6)
    (du : elmDistance e (2*j)≤Nat.log 2 p+J) (dt : t≤Nat.log 2 p+J)
    (lim : elmDistance e (2*j)+b≤2*J+17) :
    4*h+Nat.log 2 e≤e+15 := by
  have est := ok.2 p J ⟨low,r,L,m,t,b,pp,fac,mb,tb,per,shift,cap,du,dt⟩
  have small := xrh_log (W:=0) pp fac per mb tb
    (Or.inl ⟨shift,tt,by omega,rfl⟩ : XrhBranch r L m t 0 0)
  omega

theorem ybl_short (ok : YblConclusion 1177 256 716 128 768 180 102 e j h)
    (pp : p.Prime) (fac : e=p*r) (per : XrhPeriod p L b J 102)
    (mb : m<2^(b+1)) (tb : t<2^(b+1)) (shift : r=m*L+t) (tt : 1≤t) (cap : t≤6)
    (lim : elmDistance e (2*j)+b≤2*J+17) :
    4*h+Nat.log 2 e≤e+15 := by
  have size : J≤101 := by rcases per with ⟨_,eq⟩|⟨_,_,_,_,eq⟩ <;> omega
  by_cases small : Nat.log 2 e≤1177
  · exact ok.1.1.1.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨small,by omega⟩))))))
  rcases lt_or_ge e (2*j) with up|low
  · exact xrh_full ok.1 up pp fac per mb tb (Or.inl ⟨shift,tt,by omega,rfl⟩) lim
  have bound := xrh_log (W:=0) pp fac per mb tb
    (Or.inl ⟨shift,tt,by omega,rfl⟩ : XrhBranch r L m t 0 0)
  exact ybl_full ok low pp fac per mb tb shift tt cap (by omega) (by omega) lim

def YblWindow (e j p r L m t b : ℕ) : Prop :=
  let u := elmDistance e (2*j)
  m<2^(b+1) ∧ t<2^(b+1) ∧ r=m*L+t ∧ 1≤t ∧
    ((L=p-1 ∧ u+5*b≤219 ∧ 2*t+5*b≤1378 ∧ (2*j≤e ∨ 2*(t+u)+5*b≤1378)) ∨
     (∃ D, WhgPeriod p D L ∧ D<2^(b+1) ∧ 1≤b ∧ u+7*b≤219 ∧
       2*t+7*b≤1378 ∧ (2*j≤e ∨ 2*(t+u)+7*b≤1378)))

theorem ybl_window (ok : YblConclusion 1177 256 716 128 768 180 102 e j h)
    (pp : p.Prime) (fac : e=p*r) (win : YblWindow e j p r L m t b) :
    4*h+Nat.log 2 e≤e+15 := by
  obtain ⟨mb,tb,shift,tt,per⟩ := win
  rcases per with ⟨rfl,lim,dt,side⟩|⟨D,H,db,bb,lim,dt,side⟩
  · by_cases cap : t≤6
    · exact ybl_short (J:=101-2*b) ok pp fac (Or.inl ⟨rfl,by omega⟩)
        mb tb shift tt cap (by omega)
    exact vls_window ok.1.1.1 pp fac mb tb (Or.inl ⟨shift,by omega,lim,dt,side⟩)
  by_cases cap : t≤6
  · exact ybl_short (J:=101-3*b) ok pp fac (Or.inr ⟨D,H,db,bb,by omega⟩)
      mb tb shift tt cap (by omega)
  exact whg_window ok.1.1 pp fac H mb db tb bb (Or.inl ⟨shift,by omega,lim,dt,side⟩)

#print axioms ybl_full
#print axioms ybl_short
#print axioms ybl_window

end FiveSeedForest
