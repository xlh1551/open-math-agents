import DelphiniumBits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem delphinium_reduction (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (room : 3*(m-2)≤4*u+5) (small : (q-2^(m-2))^2≤2^(m-2)) :
    let w := m-2
    let z := q-2^w
    ∃ Y v L s, Delphinium (d-1) Y w u z ∧ 4≤v ∧ v%4=0 ∧
      v<L ∧ L%4=1 ∧ 2*L<w ∧ s%2=1 ∧ z=1+2^v+2^L*s := by
  obtain ⟨Y,data⟩ := delphinium_data bad H room small
  obtain ⟨v,t,vp,vr,ot,vt,vw⟩ := delphinium_odd data
  have many : t≠1 := by
    intro id
    rw [id,mul_one] at vt
    have base := waterlily_sweet bad H
    have := base.low
    exact delphinium_two base vp vw (by omega)
  obtain ⟨L,s,vl,lr,lw,co,val⟩ := delphinium_bits data vt ot many vr
  exact ⟨Y,v,L,s,data,vp,vr,vl,lr,lw,co,val⟩

#print axioms delphinium_reduction

end FiveSeedForest
