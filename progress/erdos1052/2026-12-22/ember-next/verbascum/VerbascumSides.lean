import VerbascumCombine

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vb_lower (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q) (am : A+1=2^(a+1))
    (lo : A*2^(bayWidth d-bayHeight d)≤2^a*(2^bayWidth d-d))
    (run : 2^b*(2^a*(2^bayWidth d-d)-A*2^(bayWidth d-bayHeight d))≤2^(bayWidth d-bayHeight d))
    (no : m<2*b) : 2*a<m-2 ∧ 4≤a ∧ a%2=0 ∧ q ≡ 3*2^(m-2) [MOD 15] := by
  have D := waterlily_sweet bad H
  have wm : m=m-2+2 := by have := D.high;omega
  obtain ⟨oq,ph⟩ := qm_lower H (by have := D.phase;omega) wm
  have sv := (scilla_seven (2^bayWidth d-d) u).1
  rw [H.lower.first] at sv
  obtain ⟨M,E,bal⟩ := urena_data (C:=1) (u:=u) bad (Or.inl ⟨rfl,H.lower⟩)
    (by have := H.grade;have := H.scale;omega) wm H.upper
  exact vb_combine D wm ph oq (scilla_nonzero sv) (waterlily_lower_square bad H)
    (kunzea_lower bad H) am bal lo run (by omega)

theorem vb_upper (bad : PoppyBad e d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) u t m q) (am : A+1=2^(a+1))
    (lo : A*2^(bayWidth d-bayHeight d)≤2^a*(2^bayWidth d-d))
    (run : 2^b*(2^a*(2^bayWidth d-d)-A*2^(bayWidth d-bayHeight d))≤2^(bayWidth d-bayHeight d))
    (no : m<2*b) : 2*a<m-2 ∧ 4≤a ∧ a%2=0 ∧ q ≡ 3*2^(m-2) [MOD 15] := by
  have D := waterlily_upper bad H
  have wm : m=m-2+2 := by have := D.high;omega
  obtain ⟨oq,ph⟩ := qm_upper H wm
  have sv := (scilla_seven (2^bayWidth d-d) (bayWidth d-x)).2
  rw [H.high.first] at sv
  obtain ⟨M,E,bal⟩ := urena_data (C:=2^u) (u:=u) bad (Or.inr ⟨rfl,f,x,H.hu,H.high⟩)
    (by have := H.high.split;have := H.high.lt;have := H.hu;have := H.scale;omega) wm H.top
  exact vb_combine D wm ph oq (scilla_nonzero sv) (waterlily_upper_square bad H)
    (pansy_upper bad H) am bal lo run (by omega)

#print axioms vb_lower
#print axioms vb_upper

end FiveSeedForest
