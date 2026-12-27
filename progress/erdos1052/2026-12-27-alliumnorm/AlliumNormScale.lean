import AlliumNormFixed
import Mathlib.Data.Nat.Sqrt

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H J K L M N P R T X Y a b c d h i j k m n p q r s t u v w x y : ℕ} {z : ℕ×ℕ}

-- Grow the side of the square at a fixed period. Keep all norms below H.
theorem allm_scale (pos : 0<P) (high : (32*P*(8*P))^2≤H) :
    ∃ J : ℕ, 8*P≤J ∧ 3*(16*P*J)^2≤H ∧ H<(64*P*J)^2 := by
  let J := H.sqrt/(32*P)
  have den : 0<32*P := by omega
  have side : 8*P≤J :=
    (Nat.le_div_iff_mul_le den).mpr (by rw [mul_comm];exact Nat.le_sqrt'.mpr high)
  have le : 32*P*J≤H.sqrt := Nat.mul_div_le _ _
  have lt : H.sqrt<(J+1)*(32*P) :=
    (Nat.div_lt_iff_lt_mul den).mp (show J<J+1 by omega)
  refine ⟨J,side,?_,?_⟩
  · have sq := (Nat.pow_le_pow_left le 2).trans (Nat.sqrt_le' H)
    rw [show (32*P*J)^2=4*(16*P*J)^2 by ring] at sq
    exact (Nat.mul_le_mul_right _ (by decide : 3≤4)).trans sq
  apply Nat.sqrt_lt'.mp
  exact lt.trans_le ((Nat.mul_le_mul_right (32*P) (show J+1≤2*J by omega)).trans_eq (by ring))

theorem allm_box (pos : 0<P) (hz : z∈alcPairs P 0 0 J) :
    0<alcU P 0 z.1 ∧ alcU P 0 z.1≤16*P*J ∧ 0<alcV P 0 z.2 ∧ alcV P 0 z.2≤16*P*J := by
  obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨ip,ij⟩ := mem_Icc.mp l
  obtain ⟨jp,jj⟩ := mem_Icc.mp r
  have lo := Nat.mul_le_mul_left P ip
  have hi := Nat.mul_le_mul_left P ij
  have top := Nat.mul_le_mul_left P jj
  unfold alcU alcV
  rw [mul_assoc 16 P J]
  rw [mul_one] at lo
  omega

theorem allm_size (pos : 0<P) (hz : z∈alcPairs P 0 0 J) :
    8*P<alcNorm P 0 0 z ∧ alcNorm P 0 0 z≤3*(16*P*J)^2 := by
  obtain ⟨up,u,vp,v⟩ := allm_box pos hz
  have step := Nat.mul_le_mul_left P (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1).1
  have low : 8*P≤alcU P 0 z.1 := by unfold alcU;rw [mul_one] at step;omega
  rw [alc_identity]
  constructor
  · have usq := Nat.le_mul_self (alcU P 0 z.1)
    have vsq := Nat.mul_pos vp vp
    rw [pow_two,pow_two]
    omega
  · have one := Nat.pow_le_pow_left u 2
    have two := Nat.mul_le_mul u v
    have three := Nat.pow_le_pow_left v 2
    rw [←pow_two] at two
    omega

-- The factor r measures how much of the square survives any further filters.
theorem allm_budget (pos : 0<J) (top : H<(64*P*J)^2)
    (lower : J^2≤R*A) (image : A^2≤B*(49*(16*P*J)^2*(Nat.log 2 H+1))) :
    H≤((64*P)^2*R^2*49*(16*P)^2)*B*(Nat.log 2 H+1) := by
  have square := (Nat.pow_le_pow_left lower 2).trans
    ((mul_pow R A 2).le.trans (Nat.mul_le_mul_left _ image))
  apply Nat.le_of_mul_le_mul_right _ (show 0<J^2 by positivity)
  calc
    _ ≤ (64*P*J)^2*J^2 := Nat.mul_le_mul_right _ top.le
    _ = (64*P)^2*(J^2)^2 := by ring
    _ ≤ _ := (Nat.mul_le_mul_left ((64*P)^2) square).trans_eq (by ring)

#print axioms allm_scale
#print axioms allm_box
#print axioms allm_size
#print axioms allm_budget

end FiveSeedForest
