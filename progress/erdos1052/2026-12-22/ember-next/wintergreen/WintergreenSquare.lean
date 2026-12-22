import WintergreenRecover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_square {W : ℕ} (H : DaffodilData j u l f D R q B k)
    (large : 4*f+3<l) (legal : Ivy (R-1)) (cost : 6≤f)
    (bad : PoppyBad e d) (hit : d-1=R-1+2^l*W)
    (room : M+3≤l) (val : P=(R-1)%2^M) :
    let r := xyrisBits R
    ∃S V : ℕ,S+2^(l+1)*V=2^(l+1)*P ∧ S≤R^2 ∧
      4*xyrisBits (R^2-S)≤4*r+(r+6)*(r-1) ∧
      8*Nat.log 2 P+16≤16*xyrisBits V+(f+14)*(r-1)+4*f := by
  intro r
  let y := (R-1)/2
  have odd := H.odd
  have ok : Ivy y := yucca_even legal (by omega)
  have id : R-1=2^1*y := by unfold y;omega
  obtain ⟨S,V,eq,le,_,wt,lg⟩ :=
    winter_recover H large legal cost bad hit room ok
      (show R-1=0+2^1*y by omega) (by decide : 0<2^1) (by decide) le_rfl
  rw [←id] at eq le wt lg
  have sqr : R^2=R*(R-1)+R := by
    rw [sq,Nat.mul_sub,mul_one,Nat.sub_add_cancel (by
      exact Nat.le_mul_of_pos_right _ (by omega))]
  have sub : R^2-S=R*(R-1)-S+R := by omega
  have ry : xyrisBits y=r-1 := by
    unfold r
    rw [aralia_odd odd,id,pow_one,xyris_even,Nat.add_sub_cancel]
  rw [ry] at wt lg
  have cap := winter_limit d 1 f
  refine ⟨S,V,by rw [val,eq],by omega,?_,?_⟩
  · rw [sub]
    have := xyris_add (R*(R-1)-S) R
    unfold r at *
    omega
  · rw [val]
    omega

#print axioms winter_square

end FiveSeedForest
