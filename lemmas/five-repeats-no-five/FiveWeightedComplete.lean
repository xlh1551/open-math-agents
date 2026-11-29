import FiveWeightedLeaf0
import FiveWeightedLeaf1
import FiveWeightedLeaf2
import FiveBroadUniversal
import FiveResidualComplete
namespace FiveNoFive
theorem residual11923_further {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (hit : 11923∣n) : 487∣n ∧ 631∣n ∧ 967∣n := by
  have shape := (residual11923 D big h13 hit).1
  have base := broad_cover D (shape.trans (by decide)) big h13
  have d271 : 271∣n := ordinary_successor D (by norm_num1 : Nat.Prime 11923) (by decide) (outside_actual D (by decide)) hit (by norm_num1) (by decide) (by decide)
  obtain ⟨d211,d241,d313,d373,d421,d577,d607⟩ := residual11923_forced D big h13 hit
  refine ⟨?_,?_,?_⟩
  · by_contra miss
    exact closeWeighted0 D shape big h13 d211 d241 d271 d313 d373 d421 d577 d607 hit miss base
  · by_contra miss
    exact closeWeighted1 D shape big h13 d211 d241 d271 d313 d373 d421 d577 d607 hit miss base
  · by_contra miss
    exact closeWeighted2 D shape big h13 d211 d241 d271 d313 d373 d421 d577 d607 hit miss base
end FiveNoFive
#print axioms FiveNoFive.residual11923_further
