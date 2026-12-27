import CannaRound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n b E d i F j k t : ℕ} {S : Finset ℕ}

theorem cnn_edges (lo : 1-1/(2:ℚ)^t < (F:ℚ)/2^k)
    (hi : (F:ℚ)/2^k ≤ 1+2/(2:ℚ)^t) :
    (2^t-1)*2^k < 2^t*F ∧ 2^t*F ≤ (2^t+2)*2^k := by
  have left : ((2:ℚ)^t-1)/2^t < (F:ℚ)/2^k := by
    rw [sub_div, div_self (by positivity)]
    exact lo
  have right : (F:ℚ)/2^k ≤ ((2:ℚ)^t+2)/2^t := by
    rw [add_div, div_self (by positivity)]
    exact hi
  have eq : ((2^t-1:ℕ):ℚ) = (2:ℚ)^t-1 := by
    rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))), Nat.cast_pow,
      Nat.cast_two, Nat.cast_one]
  rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (F:ℚ), ←eq] at left
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (F:ℚ)] at right
  constructor
  · exact_mod_cast left
  exact_mod_cast right

theorem cnn_deficit (D : Data n S) (pos : 0 < F) (clean : ∀ s ∈ insert 2 S, ¬s ∣ F)
    (cap : F*shiftProduct (forest (ordinary n S) F) ∣ 2*n)
    (cut : cltCut d ≤ t)
    (lo : 1-1/(2:ℚ)^t < (F:ℚ)/2^k) (hi : (F:ℚ)/2^k ≤ 1+2/(2:ℚ)^t)
    (paid : 0 < oddCost S (forest (ordinary n S) F))
    (cheap : oddCost S (forest (ordinary n S) F) < d) :
    (cltB d:ℚ)*arnRatio (forest (ordinary n S) F)+1 ≤ cltB d := by
  let Y := forest (ordinary n S) F
  let j := charge Y 2
  let M := aubOdd S Y
  have split : ascPay S Y = 2^j*M :=
    prod_insert (show 2 ∉ S from fun m => ((D.repeated 2).mp m).2.1 rfl)
  obtain ⟨big, le, odd⟩ := clt_odd D paid cheap
  change 1 < M at big
  change M ≤ 79^d at le
  have mp : 0 < M := by omega
  have small : 2*M ≤ cltB d := by unfold cltB; omega
  have room : 4*M ≤ 2^t := le_trans (by unfold cltB; omega) (clt_big cut)
  have ratio : arnRatio Y = (F:ℚ)/((2^j*M:ℕ):ℚ) := by
    have h : arnRatio Y = (F:ℚ)/(ascPay S Y:ℚ) := clt_price D pos clean cap
    rw [h, split]
  have nz : (0:ℚ) < ((2^j*M:ℕ):ℚ) := by positivity
  have top := arn_upper Y
  rw [ratio] at top
  have ceil : F ≤ 2^j*M := by exact_mod_cast (div_le_one nz).mp top
  obtain ⟨low, high⟩ := cnn_edges lo hi
  have gap := cnn_round room small odd big low high ceil
  have cast : (cltB d:ℚ)*F + ↑(2^j*M:ℕ) ≤ (cltB d:ℚ)*↑(2^j*M:ℕ) :=
    by exact_mod_cast gap
  change (cltB d:ℚ)*arnRatio Y+1 ≤ cltB d
  rw [ratio, ←mul_div_assoc, ←le_sub_iff_add_le, div_le_iff₀ nz]
  linarith only [cast]

#print axioms cnn_edges
#print axioms cnn_deficit

end FiveSeedForest
