import KunzeaTie

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kunzea_lower (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q) :
    2^(m-2)<(q-2^(m-2))^2 := by
  by_contra! close
  obtain ⟨Y,v,L,s,i,f,data⟩ := fuchsia_reduction bad H close
  obtain ⟨x,t,cut⟩ := kunzea_setup (ixia_data data)
  exact kunzea_false cut

theorem kunzea_bounds (bad : PoppyBad e d) (lower : 2*bayWidth d≤e) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let m := (u+(e+4-4*h))/2
    let q := (2^u*(2^j-d)^2+1)/d
    2^(m-2)<(q-2^(m-2))^2 ∧ 2^m<(2^m-q)^2 := by
  dsimp only
  obtain ⟨m,q,H⟩ := sweetpea_data bad lower
  rw [←H.scale,Nat.mul_div_cancel_left _ (by decide : 0<2),
    H.lower.first,Nat.mul_div_cancel_left _ H.lower.big.le]
  exact ⟨kunzea_lower bad H,waterlily_lower_square bad H⟩

#print axioms kunzea_lower
#print axioms kunzea_bounds

end FiveSeedForest
