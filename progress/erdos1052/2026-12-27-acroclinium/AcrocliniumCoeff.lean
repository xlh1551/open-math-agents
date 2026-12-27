import AcrocliniumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_coeff (dp : 1≤D) (zp : 1≤Z) (om : Odd m) (ot : Odd t)
    (mag : 2*a≤Z*H ∧ 2*b≤H) :
    let R := m*max (C*D^2) (H*D)+(elmDistance m t/2)*Z*H
    m*C≤R ∧ m*H≤R ∧ (acrL m t D C H a b).natAbs≤R := by
  intro R
  let X := max (C*D^2) (H*D)
  let δ := elmDistance m t/2
  have cx : C≤X := (Nat.le_mul_of_pos_right C (pow_pos dp 2)).trans (le_max_left _ _)
  have hx : H≤X := (Nat.le_mul_of_pos_right H dp).trans (le_max_right _ _)
  have core : ((C:ℤ)*D^2-H*D).natAbs≤X := by
    have bound : (((C*D^2:ℕ):ℤ)-((H*D:ℕ):ℤ)).natAbs≤X := by unfold X;omega
    simpa only [Nat.cast_mul,Nat.cast_pow] using bound
  have dist : ((m:ℤ)-t).natAbs=2*δ := by
    have mo := Nat.odd_iff.mp om
    have todd := Nat.odd_iff.mp ot
    unfold δ elmDistance
    omega
  have dz : 2*((a:ℤ)-b).natAbs≤Z*H := by
    have left := mag.1
    have right := mag.2.trans (Nat.le_mul_of_pos_left H zp)
    omega
  refine ⟨(Nat.mul_le_mul_left m cx).trans (Nat.le_add_right _ _),
    (Nat.mul_le_mul_left m hx).trans (Nat.le_add_right _ _),?_⟩
  unfold acrL
  apply (Int.natAbs_add_le _ _).trans
  simp only [Int.natAbs_mul,Int.natAbs_natCast,dist]
  rw [show (2*δ)*((a:ℤ)-b).natAbs=δ*(2*((a:ℤ)-b).natAbs) by ring]
  calc
    _ ≤ m*X+δ*(Z*H) := Nat.add_le_add (Nat.mul_le_mul_left m core) (Nat.mul_le_mul_left δ dz)
    _ = R := by unfold R X δ; ring

#print axioms acr_coeff

end FiveSeedForest
