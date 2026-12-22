import AniseSecond

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_mass_nonneg (D g : ℕ) : 0≤zephyrMassSum D g :=
  sum_nonneg fun _ _ => by unfold zephyrMass;positivity

theorem anise_harmonic (hr : zephyrOmit g≠0) (r : ℕ) :
    (r:ℚ)^2 ≤ 32 * aniseSigma (zephyrOmit g)^2 * zephyrMassSum ((2^r)^2) g := by
  have fst := (anise_dyadic r).trans (anise_first hr (2^r))
  have up := fst.trans (mul_le_mul_of_nonneg_right (anise_square_le (2^r))
    (mul_nonneg (anise_sigma_nonneg _) (anise_free_nonneg _ _)))
  have sec := (anise_second (2^r) g).trans (mul_le_mul_of_nonneg_right
    (anise_square_le (2^r)) (anise_mass_nonneg _ _))
  calc
    (r:ℚ)^2 = 4*((r:ℚ)/2)^2 := by ring
    _ ≤ 4*(2*(aniseSigma (zephyrOmit g)*aniseFree (2^r) g))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) up 2) (by norm_num)
    _ = 16*aniseSigma (zephyrOmit g)^2 * aniseFree (2^r) g^2 := by ring
    _ ≤ 16*aniseSigma (zephyrOmit g)^2 * (2*zephyrMassSum ((2^r)^2) g) :=
      mul_le_mul_of_nonneg_left sec (by positivity)
    _ = _ := by ring

theorem anise_per_gap (hr : zephyrOmit g≠0) (big : 256≤(2^r)^2)
    (size : ((2^r)^2)^4≤N) (hi : 4*(2^r)^2+g≤M) (large : 256*((2^r)^2)^4*g≤M) :
    (r:ℚ)^2*(zephyrExponents N M g).card ≤ 64*N*aniseSigma (zephyrOmit g)^2 := by
  exact (zephyr_weighted big size hi large (by positivity) (anise_harmonic hr r)).trans
    (le_of_eq (by ring))

#print axioms anise_mass_nonneg
#print axioms anise_harmonic
#print axioms anise_per_gap

end FiveSeedForest
