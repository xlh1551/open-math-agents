import AniseCutoff

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_total (big : 256≤(2^r)^2) (size : ((2^r)^2)^4≤N)
    (cut : r^2*M≤N) (zp : 0<Z)
    (bounds : ∀g∈zephyrGaps Z,4*(2^r)^2+g≤M ∧ 256*((2^r)^2)^4*g≤M) :
    r^2*(zephyrSmall N Z).card ≤ 6145*N*Z := by
  have localBound (g : ℕ) (hg : g∈zephyrGaps Z) :
      (r:ℚ)^2*(zephyrExponents N M g).card ≤ 64*N*aniseSigma (zephyrOmit g)^2 := by
    obtain ⟨hi,large⟩ := bounds g hg
    exact anise_per_gap (Nat.ne_of_gt (mem_Icc.mp (anise_omit hg)).1) big size hi large
  have hsum : (r:ℚ)^2*↑(∑g∈zephyrGaps Z,(zephyrExponents N M g).card) ≤
      6144*N*Z := by
    rw [Nat.cast_sum,mul_sum]
    refine (sum_le_sum localBound).trans ?_
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left (anise_gaps Z) (by positivity : (0:ℚ)≤64*N)).trans ?_
    exact le_of_eq (by ring)
  have hi : r^2*(∑g∈zephyrGaps Z,(zephyrExponents N M g).card) ≤
      6144*N*Z := by exact_mod_cast hsum
  refine (Nat.mul_le_mul_left (r^2) (zephyr_cover N M Z)).trans ?_
  rw [Nat.mul_add]
  refine (Nat.add_le_add (cut.trans (Nat.le_mul_of_pos_right N zp)) hi).trans ?_
  exact le_of_eq (by ring)

theorem anise_scaled (high : 288≤t) (low : 2^t≤N) (zp : 0<Z) (cap : 2*Z≤t) :
    (t/9)^2*(zephyrSmall N Z).card ≤ 6145*N*Z := by
  obtain ⟨big,size⟩ := anise_parameters high rfl low rfl
  exact anise_total big size (anise_cutoff high rfl low) zp fun _ hg => anise_large big hg cap

theorem anise_density (low : 2^t≤N) (zp : 0<Z) (cap : 2*Z≤t) :
    t^2*(zephyrSmall N Z).card ≤ 614500*N*Z := by
  by_cases high : 288≤t
  · have le : t≤10*(t/9) := by omega
    calc
      _ ≤ (10*(t/9))^2*(zephyrSmall N Z).card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 2)
      _ = 100*((t/9)^2*(zephyrSmall N Z).card) := by ring
      _ ≤ 100*(6145*N*Z) := Nat.mul_le_mul_left 100 (anise_scaled high low zp cap)
      _ = _ := by ring
  have small : t^2 ≤ 614500 :=
    (Nat.pow_le_pow_left (by omega : t≤288) 2).trans (by decide)
  have count : (zephyrSmall N Z).card ≤ N := by
    unfold zephyrSmall
    exact (card_filter_le _ _).trans (by rw [Nat.card_Icc];omega)
  exact (Nat.mul_le_mul small count).trans (Nat.le_mul_of_pos_right _ zp)

#print axioms anise_total
#print axioms anise_scaled
#print axioms anise_density

end FiveSeedForest
