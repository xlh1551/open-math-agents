import OxalisBlocks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oxal_forbidden (b : Oxal X A) (room : 8∣X) : A%8≠5 := by
  obtain ⟨x,legal,dv⟩ := oxal_cut b room
  have aux : Ivy (x+1-1) := by simpa using legal
  have no := iris_forbidden aux 0
  simp only [pow_zero,Nat.div_one,Nat.add_sub_cancel] at no
  omega

theorem oxal_sq (odd : Odd a) : a^2%8=1 := by
  rw [Nat.pow_mod]
  have := Nat.odd_iff.mp odd
  have h : a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 := by omega
  rcases h with h|h|h|h <;> rw [h]

theorem oxal_five_mod (eight : A%8=7) (odd : Odd a) : A*(a^2+2^1*A^2)%8=5 := by
  have oa : Odd A := Nat.odd_iff.mpr (by omega)
  rw [Nat.mul_mod,eight,Nat.add_mod,oxal_sq odd,Nat.mul_mod (2^1),oxal_sq oa]
  decide

theorem oxal_gap (D : NastData u d q A w n a t) : 3≤t := by
  have odd := Nat.odd_iff.mp D.odd
  by_contra! small
  have eq := D.digits.d₂
  have div := D.digits.index
  have np : 0<n := by
    by_contra! no
    have h := D.digits.d₀
    rw [show n=0 by omega,pow_zero,mul_one] at h
    have := D.eight
    omega
  have no := oxal_forbidden (oxal_low D.digits.two eq) (pow_dvd_pow 2 (by omega : 3≤n))
  rw [show t=1 by omega] at no
  exact no (oxal_five_mod D.eight D.oa)

#print axioms oxal_forbidden
#print axioms oxal_sq
#print axioms oxal_five_mod
#print axioms oxal_gap

end FiveSeedForest
