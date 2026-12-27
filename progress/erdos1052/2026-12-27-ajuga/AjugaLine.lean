import AjugaGrid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C E F L P X Y x : ℕ}

def ajgLine (P X Y i : ℕ) : ℕ := agsNorm (X+P*(8*Y+1)*i) Y

theorem ajg_shift (P X Y i : ℕ) : X+P*(8*Y+1)*i ≡ X [MOD P] := by
  rw [mul_assoc]
  exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)

theorem ajg_coprime (co : Nat.Coprime (8*X) (8*Y+1)) (P i : ℕ) :
    Nat.Coprime (8*(X+P*(8*Y+1)*i)) (8*Y+1) := by
  rw [show 8*(X+P*(8*Y+1)*i)=8*X+(8*Y+1)*(8*P*i) by ring]
  exact (Nat.coprime_add_mul_left_left _ _ _).mpr co

theorem ajg_line (grid : AjgGrid C x P X Y) (large : 3≤x) (i : ℕ) :
    ajgLine P X Y i%8=1 ∧
    (∀ p : ℕ, p.Prime → p∣ajgLine P X Y i → x<p ∧ p%6=1) ∧
    ∀ h : ℕ, h.Prime → 4*h≤ajgLine P X Y i+1 → 4*h+4*C*x≤ajgLine P X Y i+4*x :=
  (ajg_preserve grid large (ajg_shift P X Y i)
    (Nat.ModEq.refl _) grid.lo (ajg_coprime grid.co P i)).2

theorem ajg_strict (X Y : ℕ) (pp : 0<P) : StrictMono (ajgLine P X Y) := by
  intro i j lt
  have step := Nat.mul_lt_mul_of_pos_left lt (by positivity : 0<P*(8*Y+1))
  have up : 8*(X+P*(8*Y+1)*i)<8*(X+P*(8*Y+1)*j) := by omega
  have sq := Nat.pow_lt_pow_left up (by decide : (2:ℕ)≠0)
  have prod := Nat.mul_le_mul_right (8*Y+1) up.le
  unfold ajgLine agsNorm
  omega

theorem ajg_apart (spacing : L<P) (same : E ≡ F [MOD P]) (lt : E<F) : E+L<F := by
  have dv := (Nat.modEq_iff_dvd' lt.le).mp same
  have le := Nat.le_of_dvd (by omega : 0<F-E) dv
  omega

theorem ajg_separate (X Y i j : ℕ) (spacing : L<P)
    (lt : ajgLine P X Y i<ajgLine P X Y j) :
    ajgLine P X Y i+L<ajgLine P X Y j := by
  have md (k : ℕ) : ajgLine P X Y k ≡ agsNorm X Y [MOD P] :=
    ags_congr (ajg_shift P X Y k) (Nat.ModEq.refl _)
  exact ajg_apart spacing ((md i).trans (md j).symm) lt

#print axioms ajg_shift
#print axioms ajg_coprime
#print axioms ajg_line
#print axioms ajg_strict
#print axioms ajg_apart
#print axioms ajg_separate

end FiveSeedForest
