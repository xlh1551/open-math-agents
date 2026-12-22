import DelphiniumRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Delphinium (D Y w u z : ℕ) : Prop where
  legal : Ivy D
  iy : Ivy Y
  odd : z%2=1
  big : 1<z
  small : z^2≤2^w
  room : 3*w≤4*u+5
  high : 2^w∣Y+z
  root : ∀ r, r≤u → r≤w → (D+1)*z ≡ 1 [MOD 2^r]

theorem delphinium_data (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (room : 3*(m-2)≤4*u+5) (small : (q-2^(m-2))^2≤2^(m-2)) :
    ∃ Y, Delphinium (d-1) Y (m-2) u (q-2^(m-2)) := by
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
  obtain ⟨Y,iy,high⟩ := delphinium_read data val (by omega) small
  have oq := (glad_phase H (by have := data.phase;omega)).2.1
  have ev := dvd_pow_self 2 (show m-2≠0 by omega)
  refine ⟨Y,H.legal,iy,by omega,big,small,room,high,?_⟩
  intro r ru rw'
  rw [Nat.sub_add_cancel H.lower.big.le]
  have j := H.room
  have main := H.lower.main.of_dvd (pow_dvd_pow 2 (show r≤bayWidth d by omega))
  have dv := dvd_mul_of_dvd_left (pow_dvd_pow 2 ru) (d^2)
  have red : q ≡ q-2^(m-2) [MOD 2^r] := by
    have cut := (pow_dvd_pow 2 rw').modEq_zero_nat.add_right (q-2^(m-2))
    rwa [←val,zero_add] at cut
  exact (red.symm.mul_left d).trans (main.symm.trans (by simpa using dv.modEq_zero_nat.add_right 1))

#print axioms delphinium_data

end FiveSeedForest
