import AvenaEast

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem avn_all : ∀ R∈aurRows7,AvnDead 7 R := by
  unfold aurRows7
  refine avn_take avn_row0 ?_
  refine avn_take avn_row1 ?_
  refine avn_take avn_row2 ?_
  refine avn_take avn_row3 ?_
  refine avn_take avn_row4 ?_
  refine avn_take avn_row5 ?_
  refine avn_take avn_row6 ?_
  refine avn_take avn_row7 ?_
  refine avn_take avn_row8 ?_
  refine avn_take avn_row9 ?_
  refine avn_take avn_row10 ?_
  refine avn_take avn_row11 ?_
  refine avn_take avn_row12 ?_
  refine avn_take avn_row13 ?_
  refine avn_take avn_row14 ?_
  refine avn_take avn_row15 ?_
  refine avn_take avn_row16 ?_
  refine avn_take avn_row17 ?_
  refine avn_take avn_row18 ?_
  refine avn_take avn_row19 ?_
  refine avn_take avn_row20 ?_
  refine avn_take avn_row21 ?_
  refine avn_take avn_row22 ?_
  refine avn_take avn_row23 ?_
  refine avn_take avn_row24 ?_
  refine avn_take avn_row25 ?_
  refine avn_take avn_row26 ?_
  refine avn_take avn_row27 ?_
  refine avn_take avn_row28 ?_
  refine avn_take avn_row29 ?_
  refine avn_take avn_row30 ?_
  refine avn_take avn_row31 ?_
  refine avn_take avn_row32 ?_
  refine avn_take avn_row33 ?_
  refine avn_take avn_row34 ?_
  refine avn_take avn_row35 ?_
  refine avn_take avn_row36 ?_
  refine avn_take avn_row37 ?_
  refine avn_take avn_row38 ?_
  refine avn_take avn_row39 ?_
  refine avn_take avn_row40 ?_
  refine avn_take avn_row41 ?_
  refine avn_take avn_row42 ?_
  refine avn_take avn_row43 ?_
  refine avn_take avn_row44 ?_
  refine avn_take avn_row45 ?_
  refine avn_take avn_row46 ?_
  refine avn_take avn_row47 ?_
  refine avn_take avn_row48 ?_
  refine avn_take avn_row49 ?_
  refine avn_take avn_row50 ?_
  refine avn_take avn_row51 ?_
  refine avn_take avn_row52 ?_
  refine avn_take avn_row53 ?_
  refine avn_take avn_row54 ?_
  refine avn_take avn_row55 ?_
  refine avn_take avn_row56 ?_
  refine avn_take avn_row57 ?_
  refine avn_take avn_row58 ?_
  refine avn_take avn_row59 ?_
  refine avn_take avn_row60 ?_
  refine avn_take avn_row61 ?_
  refine avn_take avn_row62 ?_
  refine avn_take avn_row63 ?_
  refine avn_take avn_row64 ?_
  refine avn_take avn_row65 ?_
  refine avn_take avn_row66 ?_
  refine avn_take avn_row67 ?_
  refine avn_take avn_row68 ?_
  refine avn_take avn_row69 ?_
  refine avn_take avn_row70 ?_
  refine avn_take avn_row71 ?_
  refine avn_take avn_row72 ?_
  refine avn_take avn_row73 ?_
  refine avn_take avn_row74 ?_
  refine avn_take avn_row75 ?_
  refine avn_take avn_row76 ?_
  refine avn_take avn_row77 ?_
  refine avn_take avn_row78 ?_
  refine avn_take avn_row79 ?_
  refine avn_take avn_row80 ?_
  refine avn_take avn_row81 ?_
  refine avn_take avn_row82 ?_
  refine avn_take avn_row83 ?_
  refine avn_take avn_row84 ?_
  refine avn_take avn_row85 ?_
  refine avn_take avn_row86 ?_
  refine avn_take avn_row87 ?_
  refine avn_take avn_row88 ?_
  refine avn_take avn_row89 ?_
  refine avn_take avn_row90 ?_
  refine avn_take avn_row91 ?_
  refine avn_take avn_row92 ?_
  refine avn_take avn_row93 ?_
  refine avn_take avn_row94 ?_
  refine avn_take avn_row95 ?_
  refine avn_take avn_row96 ?_
  refine avn_take avn_row97 ?_
  refine avn_take avn_row98 ?_
  refine avn_take avn_row99 ?_
  refine avn_take avn_row100 ?_
  refine avn_take avn_row101 ?_
  refine avn_take avn_row102 ?_
  refine avn_take avn_row103 ?_
  refine avn_take avn_row104 ?_
  refine avn_take avn_row105 ?_
  refine avn_take avn_row106 ?_
  refine avn_take avn_row107 ?_
  refine avn_take avn_row108 ?_
  refine avn_take avn_row109 ?_
  refine avn_take avn_row110 ?_
  refine avn_take avn_row111 ?_
  refine avn_take avn_row112 ?_
  refine avn_take avn_row113 ?_
  refine avn_take avn_row114 ?_
  refine avn_take avn_row115 ?_
  refine avn_take avn_row116 ?_
  refine avn_take avn_row117 ?_
  refine avn_take avn_row118 ?_
  refine avn_take avn_row119 ?_
  exact avn_last avn_row120

variable {n L M : ℕ}

theorem avn_empty : AurReach 7 ∅ := by
  intro p S T m cost
  obtain ⟨r,z,w,d,A,k,C,h,st⟩ := aur_seven m cost
  exact (avn_all _ h C st).elim

theorem avn_result (m : T∈ascCandidates S p) :
    3≤oddCost S T :=
  aur_result avn_empty m

theorem avn_complete (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    3≤K ∧ ∃ p : ℕ,p≤e ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧
      ¬(arnU p).Prime ∧ e≤p^(2^(K-3)) :=
  aur_complete avn_empty D large

theorem avn_beyond (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤M)
    (exceed : L^(2^(M-3))<padicValNat 2 n) :
    ∃ p : ℕ,L<p ∧ p≤padicValNat 2 n ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧
      ArnSeed n S p ∧ ¬(arnU p).Prime :=
  aur_beyond avn_empty D large cap exceed

theorem avn_three (D : Data n S) (large : 17≤padicValNat 2 n)
    (cheap : oddCost S (sourceForest n S 2)≤3) :
    let e := padicValNat 2 n
    oddCost S (sourceForest n S 2)=3 ∧ e.Prime ∧ 31≤e ∧ ¬(arnU e).Prime ∧
      ∃ T∈ascCandidates S e,oddCost S T=3 :=
  aur_three avn_empty D large cheap

theorem avn_more (D : Data n S) (large : 17≤padicValNat 2 n)
    (bad : ¬(padicValNat 2 n).Prime ∨ (arnU (padicValNat 2 n)).Prime) :
    4≤oddCost S (sourceForest n S 2) :=
  aur_more avn_empty D large bad

#print axioms avn_all
#print axioms avn_empty
#print axioms avn_result
#print axioms avn_complete
#print axioms avn_beyond
#print axioms avn_three
#print axioms avn_more

end FiveSeedForest
