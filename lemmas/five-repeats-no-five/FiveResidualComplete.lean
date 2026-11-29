import FiveResidualLeaf0
import FiveResidualLeaf1
import FiveResidualLeaf2
import FiveResidualLeaf3
import FiveResidualLeaf4
import FiveResidualLeaf5
import FiveResidualLeaf6
import FiveSideUniversal
namespace FiveNoFive
theorem residual11923_forced {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (hit : 11923∣n) : 211∣n ∧ 241∣n ∧ 313∣n ∧ 373∣n ∧ 421∣n ∧ 577∣n ∧ 607∣n := by
  have shape := (residual11923 D big h13 hit).1
  have base := side_cover D (shape.trans (by decide)) big h13
  have child : 271∣n := ordinary_successor D (by norm_num1 : Nat.Prime 11923) (by decide) (outside_actual D (by decide)) hit (by norm_num1) (by decide) (by decide)
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · by_contra miss
    exact closeResidual0 D shape big h13 child hit miss base
  · by_contra miss
    exact closeResidual1 D shape big h13 child hit miss base
  · by_contra miss
    exact closeResidual2 D shape big h13 child hit miss base
  · by_contra miss
    exact closeResidual3 D shape big h13 child hit miss base
  · by_contra miss
    exact closeResidual4 D shape big h13 child hit miss base
  · by_contra miss
    exact closeResidual5 D shape big h13 child hit miss base
  · by_contra miss
    exact closeResidual6 D shape big h13 child hit miss base
end FiveNoFive
#print axioms FiveNoFive.residual11923_forced
