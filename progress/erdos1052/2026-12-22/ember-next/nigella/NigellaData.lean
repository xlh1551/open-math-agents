import NigellaRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ng_data (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (large : 2*g<u) :
    5*e<(2^g-1)*ngRoom e u g ∧
    ∃ k q, Sweetpea e d (bayWidth d) (bayHeight d) u g k q ∧
      5*e*(2^k-q)<2^k*ngRoom e u g ∧
      (2*(2^bayWidth d-d)<3*2^(bayWidth d-bayHeight d) →
        2*u^2+9*e<(3*e+u)*g+51*u ∧
        (9≤k → 10*u^2+54*e<5*((3*e+u)*g)+318*u)) := by
  obtain ⟨close,k,q,H,gain⟩ := mu_data bad dist gap large
  have up := H.odd.pos
  have split := H.lower.split
  have gp := H.gap
  have sc := H.scale
  refine ⟨ng_auto gain up split close gp,k,q,H,
    ng_lower gain up split close (jb_odd H).pos H.upper,fun low => ?_⟩
  obtain ⟨three,seven⟩ := ng_small (bell_band bad H) low (by omega)
  have one := ng_gain gain up split (P:=3) (Q:=1) (a:=3) (b:=2)
    (by simpa using three) (by decide) (by decide) (by decide)
  norm_num at one
  refine ⟨by omega,fun high => ?_⟩
  have two := ng_gain gain up split (P:=7) (Q:=2) (a:=9) (b:=5)
    (seven high) (by decide) (by decide) (by decide)
  norm_num at two
  omega

#print axioms ng_data

end FiveSeedForest
