import WahlenbergiaWord
import WahlenbergiaNegative

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

def WhgBranch (p r L m t u e j W K : ℕ) : Prop :=
  (r=m*L+t ∧ 7≤t ∧ u≤Nat.log 2 p+K ∧ t≤Nat.log 2 p+K ∧
    (2*j≤e ∨ u+t≤Nat.log 2 p+K) ∧ W=u) ∨
  (r+t=m*L ∧ 1≤t ∧ 1≤r ∧ u+t≤Nat.log 2 p+K ∧ W=u+2*t)

def WhgFamily (B e j p W K : ℕ) : Prop :=
  ∃ r D L m t b : ℕ, p.Prime ∧ e=p*r ∧ WhgPeriod p D L ∧
    m<2^(b+1) ∧ D<2^(b+1) ∧ t<2^(b+1) ∧ 1≤b ∧ 3*b+1+K=B ∧
    WhgBranch p r L m t (elmDistance e (2*j)) e j W K

theorem whg_mem (bad : PoppyBad e d) (fam : WhgFamily B e (bayWidth d) p W K)
    (base : 1≤R) (br : B≤R) (large : 64*R≤e)
    (fail : e+W+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    e%2^R∈whgAll false R B ∪ whgAll true R B := by
  have width : R≤bayWidth d := by
    have := (quill_facts bad).2.2.2.1
    unfold elmDistance at this
    omega
  obtain ⟨r,D,L,m,t,b,pp,fac,per,mb,db,tb,bb,eq,branch⟩ := fam
  rcases branch with ⟨shift,tt,du,dt,side,rfl⟩|⟨shift,tt,_,cap,rfl⟩
  · obtain ⟨ot,_,q,C,data,s,sg,hit⟩ := whg_positive bad rfl pp fac per shift tt (by omega) du dt side fail
    exact mem_union_left _ (whg_word (neg:=false) bad data fac per shift base width ot mb db tb bb eq sg hit)
  obtain ⟨ot,q,C,data,s,sg,hit⟩ := whg_negative bad rfl pp fac per shift tt cap fail
  exact mem_union_right _ (whg_word (neg:=true) bad data fac per shift base width ot mb db tb bb eq sg hit)

#print axioms whg_mem

end FiveSeedForest
