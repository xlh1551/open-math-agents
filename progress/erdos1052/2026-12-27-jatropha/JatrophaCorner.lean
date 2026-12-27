import JatrophaRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem jtr_corner (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (side : 2*bayWidth d≤e) (near : e≤2*bayWidth d+30)
    (small : e+4-4*bayHeight d≤80) :
    ∃ u m q, IstData e d (bayWidth d) (bayHeight d) u m q ∧
      bayHeight d%60=13 ∧ 48≤m ∧ m≤51 ∧ u=2*m-73 := by
  obtain ⟨u,m,q,H⟩ := ist_record bad side
  obtain ⟨_,ee,e5,far,_⟩ := jtr_facts bad pp fac H
  obtain ⟨h3,h5⟩ := jtr_height_residues bad H
  have deep := ist_gap bad H
  have odd := H.odd
  have sc := H.scale
  have sp := H.lower.split
  have phase := H.phase
  have res := H.res
  have g : e+4-4*bayHeight d=73 := by omega
  refine ⟨u,m,q,H,by omega,by omega,by omega,by omega⟩

#print axioms jtr_corner

end FiveSeedForest
