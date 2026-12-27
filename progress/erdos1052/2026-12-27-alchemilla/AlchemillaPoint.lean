import AlchemillaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C J L P X Y p x : ℕ} {z : ℕ×ℕ}

theorem alc_move (P X i : ℕ) : X+P*i ≡ X [MOD P] :=
  Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)

theorem alc_congr (P X Y : ℕ) (z : ℕ×ℕ) :
    alcNorm P X Y z ≡ agsNorm X Y [MOD P] :=
  ags_congr (alc_move P X z.1) (alc_move P Y z.2)

theorem alc_separate (P X Y : ℕ) (z w : ℕ×ℕ) (spacing : L<P)
    (lt : alcNorm P X Y z<alcNorm P X Y w) :
    alcNorm P X Y z+L<alcNorm P X Y w :=
  ajg_apart spacing ((alc_congr P X Y z).trans (alc_congr P X Y w).symm) lt

theorem alc_point (grid : AjgGrid C x P X Y) (large : 3≤x)
    (mem : z∈alcPairs P X Y J) :
    alcNorm P X Y z%8=1 ∧
    (∀ p : ℕ, p.Prime → p∣alcNorm P X Y z → x<p ∧ p%6=1) ∧
    ∀ h : ℕ, h.Prime → 4*h≤alcNorm P X Y z+1 → 4*h+4*C*x≤alcNorm P X Y z+4*x := by
  have lo := grid.lo
  have co := (mem_filter.mp mem).2
  exact (ajg_preserve grid large (alc_move P X z.1) (alc_move P Y z.2)
    (by omega) co).2

-- These two exclusions hold even for nonprimitive coordinate pairs.
theorem alc_avoid (grid : AjgGrid C x P X Y) (large : 16≤x)
    (pp : p.Prime) (du : p∣alcU P X z.1) (dv : p∣alcV P Y z.2) :
    x<p ∧ ¬p∣8*P := by
  have lo := grid.lo
  have above : 8*x^4<alcNorm P X Y z :=
    ags_large (by omega : x^4<Y+P*z.2)
  have div : p∣alcNorm P X Y z := by
    rw [alc_identity]
    exact dvd_add (dvd_add (dvd_pow du (by decide)) (dvd_mul_of_dvd_left du _))
      (dvd_pow dv (by decide))
  obtain ⟨unit,safe,_⟩ := grid.carry _ (alc_congr P X Y z)
    (ags_mod_eight _ _) above
  have gt : x<p := lt_of_not_ge fun le => safe p pp le div
  refine ⟨gt,?_⟩
  intro hit
  rcases pp.dvd_mul.mp hit with eight|period
  · have := Nat.le_of_dvd (by decide : 0<8) eight
    omega
  have := Nat.eq_one_of_dvd_coprimes unit period div
  omega

#print axioms alc_move
#print axioms alc_congr
#print axioms alc_separate
#print axioms alc_point
#print axioms alc_avoid

end FiveSeedForest
