import AsterTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aster_weighted (E N g : ℕ) (big : 225≤X) (high : 252≤t)
    (cap : t^2*(9*X^4*t) ≤ 2^t) :
    ((asterSlice E N (9*X^4*t) g).card:ℚ)*zephyrMassSum X g ≤
      ((N/48+1:ℕ):ℚ)+(X:ℚ)^4 := by
  obtain ⟨u,le⟩ := aster_transfer big high cap E N g
  have cmp : ((asterSlice E N (9*X^4*t) g).card:ℚ) ≤ (asterSurvivors (N/48+1) X g u).card := by
    exact_mod_cast le
  exact (mul_le_mul_of_nonneg_right cmp (anise_mass_nonneg X g)).trans
    (aster_sieve (by omega) g u _)

theorem aster_per_gap (E : ℕ) (high : 252≤t) (eq : r=t/9) (xe : X=(2^r)^2)
    (low : 2^t≤N) (nz : zephyrOmit g≠0) :
    (t:ℚ)^2*(asterSlice E N (9*X^4*t) g).card ≤ 64*N*aniseSigma (zephyrOmit g)^2 := by
  obtain ⟨big,sq,cap,_⟩ := aster_cutoff high eq xe (le_refl (2^t))
  have mass := anise_harmonic nz r
  rw [←xe] at mass
  have ss : (t:ℚ)^2 ≤ 90*(r:ℚ)^2 := by exact_mod_cast sq
  have limN := (aster_cutoff high eq xe low).2.2.2
  have aux : 45*(((N/48+1:ℕ):ℚ)+(X:ℚ)^4) ≤ N := by
    exact_mod_cast limN
  let P : ℚ := (asterSlice E N (9*X^4*t) g).card
  let z := aniseSigma (zephyrOmit g)^2
  have zp : 0 ≤ z := sq_nonneg _
  have pp : 0 ≤ P := Nat.cast_nonneg _
  calc
    _ ≤ (90*(32*z*zephyrMassSum X g))*P :=
      mul_le_mul_of_nonneg_right (ss.trans (mul_le_mul_of_nonneg_left mass (by norm_num))) pp
    _ = (64*z)*(45*(P*zephyrMassSum X g)) := by ring
    _ ≤ (64*z)*N := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (aster_weighted E N g big high cap) (by norm_num : (0:ℚ)≤45)).trans aux)
      (by positivity)
    _ = _ := by unfold z; ring

#print axioms aster_weighted
#print axioms aster_per_gap

end FiveSeedForest
