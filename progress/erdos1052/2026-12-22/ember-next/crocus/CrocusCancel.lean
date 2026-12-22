import CrocusNonzero

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}

theorem crocus_cancel (det : CrocusDet i w Q X Y H Z Δ)
    (zero : Y^2+Δ*Z=0) :
    (2:ℤ)^i ∣ 2*(Q*Δ-Y*Z) ∧ 2*(Q*Δ-Y*Z)≠0 := by
  obtain ⟨r,hr,eq⟩ := crocus_parity det
  have mul : (-(Q*Δ))%2=1 := by
    have : Q*Δ%2=1 := by rw [Int.mul_emod,det.oq,det.od];decide
    omega
  have id : (2:ℤ)^w*(-(Q*Δ))=2^(i+1)*r := by rw [←eq,zero];ring
  have time := le_antisymm (crocus_order hr id.symm) (crocus_order mul id)
  have line := crocus_identity det
  rw [zero,time,pow_succ _ i] at line
  have factor : 2*(Q*Δ-Y*Z)=2^i*(Z^2-8*(Q*Y)) := by
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^i≠0)
    linear_combination -line
  have odd : Z^2%2=1 := by rw [sq,Int.mul_emod,det.oz];decide
  rw [factor]
  exact ⟨dvd_mul_right _ _,mul_ne_zero (by positivity) (by omega)⟩

theorem crocus_zero (det : CrocusDet i w Q X Y H Z Δ)
    (bd : CrocusEst a b L R Q Y Z Δ) (hi : b≤ i) (zero : Y^2+Δ*Z=0) :
    4*b≤3*a+L+2*R+2 ∨ b≤2*R+2 := by
  obtain ⟨dv,nz⟩ := crocus_cancel det zero
  have qd : 2^(b+2*b)*|Q*Δ|≤2^(b+2*b+(R+R)) := by
    rw [abs_mul,pow_add _ (b+2*b),pow_add _ R]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul bd.q bd.disc (abs_nonneg _) (by positivity)) (by positivity)
  have yz := crocus_mul bd.y bd.z
  rw [←abs_neg (Y*Z)] at yz
  have sum := crocus_add qd yz
  rw [←sub_eq_add_neg] at sum
  have two : (2:ℤ)^0*|(2:ℤ)|≤2^1 := by decide
  have high := crocus_log dv nz (crocus_mul two sum)
  omega

theorem crocus_det_bound (det : CrocusDet i w Q X Y H Z Δ)
    (bd : CrocusEst a b L R Q Y Z Δ) (hi : b≤ i) (start : a+v≤b) :
    5*v≤L+6*R+2 := by
  have low := crocus_log (by simp) (show Y≠0 by have := det.oy;omega) bd.y (i := 0)
  have high := crocus_log (by simp) (show Z≠0 by have := det.oz;omega) bd.z (i := 0)
  by_cases eq : Y^2+Δ*Z=0
  · have := crocus_zero det bd hi eq
    omega
  have := crocus_nonzero det bd hi eq
  omega

#print axioms crocus_cancel
#print axioms crocus_zero
#print axioms crocus_det_bound

end FiveSeedForest
