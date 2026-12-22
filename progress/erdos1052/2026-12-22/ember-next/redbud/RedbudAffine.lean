import RedbudExpansion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ}

def redbudDelta (D L : ℕ) (f : ℕ → ℕ) (i : ℕ) := (L*f (i+1))%D

theorem redbud_stable (cube : D∣L^3)
    (steps : ∀ i≤N, f i ≡ (1+L)*f (i+1) [MOD D])
    (hi : i≤N+1) : L^2*f 0 ≡ L^2*f i [MOD D] := by
  induction i with
  | zero => exact Nat.ModEq.refl _
  | succ i ih =>
    apply (ih (by omega)).trans
    apply ((steps i (by omega)).mul_left (L^2)).trans
    rw [show L^2*((1+L)*f (i+1))=L^2*f (i+1)+L^3*f (i+1) by ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left cube _)

theorem redbud_affine (cube : D∣L^3)
    (steps : ∀ i≤N, f i ≡ (1+L)*f (i+1) [MOD D])
    (hi : i≤N) : redbudDelta D L f i+i*(L^2*f 0) ≡ redbudDelta D L f 0 [MOD D] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [Nat.succ_mul,add_comm (i*(L^2*f 0)),←add_assoc]
    apply Nat.ModEq.trans _ (ih (by omega))
    apply Nat.ModEq.add_right
    have s := (steps (i+1) (by omega)).mul_left L
    rw [show L*((1+L)*f (i+1+1))=L*f (i+1+1)+L^2*f (i+1+1) by ring] at s
    have move := (Nat.mod_modEq (L*f (i+1+1)) D).add
      (redbud_stable cube steps (by omega : i+1+1≤N+1))
    exact (move.trans s.symm).trans (Nat.mod_modEq _ _).symm

#print axioms redbud_stable
#print axioms redbud_affine

end FiveSeedForest
