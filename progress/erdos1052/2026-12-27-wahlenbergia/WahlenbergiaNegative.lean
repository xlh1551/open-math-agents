import WahlenbergiaPositive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem whg_negative (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (fac : e=p*r) (per : WhgPeriod p D L)
    (shift : r+t=m*L) (tt : 1≤t)
    (cap : u+t≤Nat.log 2 p+K)
    (fail : e+(u+2*t)+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    t%2=1 ∧ ∃ q C, KalmiaSide e d (bayWidth d) (bayHeight d) u q C ∧
      ∃ s : ℕ, s<2 ∧ UroSigned K p (vlsLeft s t u q) (vlsRight s t u C) := by
  obtain ⟨q,C,l,side,res,legal,ou,scale,small⟩ := vls_grade bad dist pp fail
  obtain ⟨N,span,period⟩ := whg_span fac per m
  have er : e+t=2*N := by omega
  obtain ⟨ot,s,hs,md⟩ := whg_negative_sign bad side pp fac er period
  have ne := vls_exclude bad dist side res legal ou scale tt s
  obtain ⟨hx,hy⟩ := vls_negative_size side pp ou tt small cap s
  exact ⟨ot,q,C,side,s,hs,vls_difference md ne hx hy⟩

#print axioms whg_negative

end FiveSeedForest
