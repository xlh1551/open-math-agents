import EuphorbiaRigid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem euphorbia_lower (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (room : 3*g≤5*u+22) : 2^(m-2)<(q-2^(m-2))^2 := by
  have scale := H.scale
  by_contra! close
  obtain ⟨Y,v,L,s,data,vp,vr,vl,lr,lw,co,val⟩ := delphinium_reduction bad H (by omega) close
  exact euphorbia_rigid data vp vr vl lr lw co val

theorem euphorbia_prime (bad : PoppyBad e d) (ep : e.Prime) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    ∃ m q k, GingerRecord e d j h u g m q k ∧
      2^(m-2)<(q-2^(m-2))^2 ∧ 2^m<(2^m-q)^2 := by
  obtain ⟨m,q,k,H,_⟩ := dog_prime bad ep
  have sw := queenflower_sweet bad H
  have := H.dist
  have := H.cap
  exact ⟨m,q,k,H,euphorbia_lower bad sw (by omega),waterlily_lower_square bad sw⟩

theorem euphorbia_bounds (bad : PoppyBad e d) (lower : 2*bayWidth d≤e)
    (room : 3*(e+4-4*bayHeight d)≤5*(e-2*bayWidth d)+22) :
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
  exact ⟨euphorbia_lower bad H room,waterlily_lower_square bad H⟩

#print axioms euphorbia_lower
#print axioms euphorbia_prime
#print axioms euphorbia_bounds

end FiveSeedForest
