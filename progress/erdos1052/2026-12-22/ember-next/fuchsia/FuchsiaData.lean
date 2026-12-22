import FuchsiaPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Fuchsia (D Y w u z : ℕ) : Prop where
  legal : Ivy D
  iy : Ivy Y
  odd : z%2=1
  big : 1<z
  small : z^2≤2^w
  ou : u%2=1
  ed : D%2=0
  high : 2^w∣Y+z
  root : (D+1)*z ≡ 2^u*(D+1)^2+1 [MOD 2^w]
  zm : z ≡ 2*2^w [MOD 15]
  even : w%2=0

theorem fuchsia_data (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (small : (q-2^(m-2))^2≤2^(m-2)) :
    ∃ Y, Fuchsia (d-1) Y (m-2) u (q-2^(m-2)) := by
  have data := waterlily_sweet bad H
  have val := (Nat.add_sub_of_le data.low.le).symm
  have low := data.low
  have cube := xylosma_cube bad H
  have wp : 0<2^(m-2) := by positivity
  have big : 1<q-2^(m-2) := by
    by_contra! sm
    have := Nat.pow_le_pow_left sm 3
    omega
  have depth : 2^2≤2^(m-2) := (Nat.pow_le_pow_left big 2).trans small
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp depth
  obtain ⟨Y,iy,sum⟩ := fuchsia_read data val (by omega) small
  obtain ⟨zm,even⟩ := fuchsia_phase H data.phase iy val (by omega) sum
  have oq := (glad_phase H (by have := data.phase;omega)).2.1
  have ev := dvd_pow_self 2 (show m-2≠0 by omega)
  refine ⟨Y,H.legal,iy,by omega,big,small,Nat.odd_iff.mp H.odd,?_,?_,?_,zm,even⟩
  · have := H.eight;omega
  · exact (Nat.dvd_add_left (dvd_mul_left (2^(m-2)) 2)).mp (by rw [sum];exact dvd_mul_left _ _)
  rw [Nat.sub_add_cancel H.lower.big.le]
  have scale : 2*m+4*bayHeight d=e+elmDistance e (2*bayWidth d)+4 := by
    have := H.grade;have := H.scale;have := H.lower.split;unfold elmDistance;omega
  obtain ⟨_,_,time,_⟩ := yam_room bad scale
  have main := H.lower.main.of_dvd (pow_dvd_pow 2 (show m-2≤bayWidth d by omega))
  have qr : q ≡ q-2^(m-2) [MOD 2^(m-2)] := by
    have cut := (dvd_refl (2^(m-2))).modEq_zero_nat.add_right (q-2^(m-2))
    rwa [←val,zero_add] at cut
  exact (qr.symm.mul_left d).trans main.symm

#print axioms fuchsia_data

end FiveSeedForest
