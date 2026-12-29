import Viola53Middle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n p : ℕ} {S : Finset ℕ}

theorem vla_cube (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (low : 31 ≤ p) (cube : p^3 = padicValNat 2 n) : False := by
  obtain ⟨b, sel, ready, step⟩ := val_complete D large cost at60
  have limit := vrb_length low (by decide : 0 < 3) cube ready step
  have yes : b = true := by
    cases b
    · exact ((show ¬3 ≤ vrbHeight false by decide) limit).elim
    rfl
  subst b
  have high : 1 < p := by omega
  have top : p^3 ∣ padicValNat 2 n := cube.dvd
  have dv : p^2 ∣ p^3 := pow_dvd_pow _ (by decide)
  have pd : p ∣ p^2 := dvd_pow_self _ (by decide)
  have td := dv.trans top
  have lt : p < p^2 := by
    simpa only [pow_one] using Nat.pow_lt_pow_right high (by decide : 1 < 2)
  have upper := Nat.pow_lt_pow_right high (by decide : 2 < 3)
  have x := vrb_member (ready _ (pd.trans td) (by omega))
  have y := vrb_member (ready _ td (by omega))
  have z := vrb_member (ready _ top (by omega))
  have xy := step _ _ td (by omega : 3 ≤ p) lt pd
  have yz := step _ _ top (by omega : 3 ≤ p^2) upper dv
  have rank := (vrb_rank true _ y).2.2 _ z yz
  have proper := rank.trans_le (vrb_rank true _ z).2.1
  have shape := (scl_equality D large cost).1
  have vector : chvVector (sourceForest n S 2) 53 = tmxH50.1 :=
    ((trx_complete D large cost).2 at60).2.1
  rcases vla_chains _ x _ y xy.le.1 xy.le.2 xy.ne proper with a | ⟨first, second⟩
  · obtain ⟨sub, closed, _, one, mask, lo, hi⟩ :=
      vla_band D large shape vector sel (pd.trans td) low a vla_fits.1
    exact vla_force D shape sub closed one mask lo hi
  obtain ⟨_, _, other, left, km, lo, _⟩ :=
    vla_band D large shape vector sel (pd.trans td) low first vla_fits.2.1
  obtain ⟨inside, closed, _, right, um, _, hi⟩ :=
    vla_band D large shape vector sel td (by omega) second vla_fits.2.2
  have sub : arnForest n S p ⊆ arnForest n S (p^2) :=
    arn_mono _ (arn_div (arn_restrict (arn_start D) td).odd pd)
  exact vla_middle D shape sub inside closed other left right km um lo hi

/-- At index sixty, the binary exponent can only be a prime
or a prime square. -/
theorem vla_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ∃ p : ℕ, p.Prime ∧ 163 ≤ p ∧ p % 6 = 1 ∧
      (padicValNat 2 n = p ∨ padicValNat 2 n = p^2) := by
  obtain ⟨p, k, pr, low, res, pos, top, _, eq⟩ := vrc_complete D large cost at60
  refine ⟨p, pr, low, res, ?_⟩
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · exact Or.inl (by simpa only [pow_one] using eq.symm)
  · exact Or.inr eq.symm
  exact (vla_cube D large cost at60 (by omega : 31 ≤ p) eq).elim

#print axioms vla_cube
#print axioms vla_complete

end FiveSeedForest
