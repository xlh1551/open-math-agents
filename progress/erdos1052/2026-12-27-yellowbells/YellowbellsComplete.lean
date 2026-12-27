import YellowbellsApplications
import YellowbellsPoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem ybl_quarter (fac : e=p*r) (res : p%16=1) (power : 2^(p/4) ≡ 1 [MOD p])
    (shift : r=m*(p/2)+t) : YblAligned e p t := by
  refine ⟨p/4*(2*r+m),?_,dvd_mul_of_dvd_left (by omega) _,?_⟩
  · calc
      e = (4*(p/4)+1)*r := by rw [fac,show 4*(p/4)+1=p by omega]
      _ = 4*(p/4)*r+r := by ring
      _ = 4*(p/4)*r+(m*(2*(p/4))+t) := by rw [show 2*(p/4)=p/2 by omega,←shift]
      _ = _ := by ring
  rw [pow_mul]
  simpa only [one_pow] using power.pow (2*r+m)

theorem ybl_half_point {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (res : p%16=1)
    (power : 2^(p/4) ≡ 1 [MOD p]) (shift : r=7*(p/2)+1)
    (width : elmDistance (padicValNat 2 n) (2*bayWidth d)≤20 ∨
      (padicValNat 2 n<2*bayWidth d ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤24)) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  have aligned := ybl_quarter fac res power shift
  have per := whg_half pp (by omega)
  refine ybl_point_aligned H free pp fac (Or.inr ⟨1,per⟩) shift (by decide) aligned
    (Or.inr (by omega)) ?_
  rcases width with small|⟨up,small⟩
  · exact ybl_ratio (b:=2) (m:=7) (z:=30) small (by decide) (by omega)
      (by unfold yblAlignedFloor;split <;> omega) (by decide)
  exact ybl_ratio (b:=2) (m:=7) (z:=120) small (by decide) (by omega)
    (by unfold yblAlignedFloor;split <;> omega) (by decide)

theorem ybl_integer_point {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (res : p%4=1)
    (shift : r=m*(p-1)+t) (om : m%2=1) (ot : t%2=1)
    (lo : 3≤t) (hi : t≤35) (tm : t≤m)
    (bound : 2^elmDistance (padicValNat 2 n) (2*bayWidth d)*m≤58982400) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  have pos := pp.pos
  have lim : elmDistance (padicValNat 2 n) (2*bayWidth d)≤39 := by
    by_contra! gt
    have pw := Nat.pow_le_pow_right (by decide : 0<2) gt
    have step := Nat.le_mul_of_pos_right (2^elmDistance (padicValNat 2 n) (2*bayWidth d)) (show 0<m by omega)
    omega
  have slope : r≤m*p := by
    have id : m*(p-1)+m=m*p := by rw [←Nat.mul_succ,show (p-1).succ=p by omega]
    omega
  refine ybl_point_aligned H free pp fac (Or.inl rfl) shift hi
    (ybl_align pp fac res shift om ot) (Or.inr lim) ?_
  exact ybl_ratio (b:=1) (m:=m) (z:=120) le_rfl (by decide) (by omega)
    (by unfold yblAlignedFloor;split <;> omega) bound

#print axioms ybl_quarter
#print axioms ybl_half_point
#print axioms ybl_integer_point

end FiveSeedForest
