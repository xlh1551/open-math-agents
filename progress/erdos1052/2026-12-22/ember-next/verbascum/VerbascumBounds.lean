import VerbascumSides

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem verbascum_bounds (a b : ℕ) (bad : PoppyBad e d) :
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    let m := (e+u+4-4*h)/2
    let q := if 2*j≤e then (2^u*(2^j-d)^2+1)/d else ((2^j-d)^2+2^u)/d
    let D := 2^j-d
    let X := 2^(j-h)
    let A := 2^(a+1)-1
    A*X≤2^a*D → 2^b*(2^a*D-A*X)≤X → m<2*b →
      2*a<m-2 ∧ 4≤a ∧ a%2=0 ∧ q ≡ 3*2^(m-2) [MOD 15] := by
  dsimp only
  have am : 2^(a+1)-1+1=2^(a+1) :=
    Nat.sub_add_cancel (by positivity : 0<2^(a+1))
  split
  next side =>
    obtain ⟨m,q,H⟩ := sweetpea_data bad side
    have eu : elmDistance e (2*bayWidth d)=e-2*bayWidth d := by unfold elmDistance;omega
    have me : (e+(e-2*bayWidth d)+4-4*bayHeight d)/2=m := by
      have := H.grade;have := H.scale;omega
    rw [eu,me,H.lower.first,Nat.mul_div_cancel_left _ H.lower.big.le]
    exact vb_lower bad H am
  next ns =>
    have side : e<2*bayWidth d := by omega
    obtain ⟨f,x,m,q,H,_⟩ := eust_data bad side (R:=(2:ℤ)^(e/2)) (Int.ModEq.refl _)
    have eu : elmDistance e (2*bayWidth d)=2*bayWidth d-e := by unfold elmDistance;omega
    have me : (e+(2*bayWidth d-e)+4-4*bayHeight d)/2=m := by have := H.scale;omega
    have main := H.high.first
    rw [←H.hu] at main
    rw [eu,me,main,Nat.mul_div_cancel_left _ H.high.big.le]
    exact vb_upper bad H am

#print axioms verbascum_bounds

end FiveSeedForest
