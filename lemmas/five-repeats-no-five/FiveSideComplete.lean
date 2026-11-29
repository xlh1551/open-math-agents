import FiveSideLeaf0
import FiveSideUniversal
namespace FiveNoFive
theorem forced541_of_53_odd_half {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (shape : S={11,17,19,53,79}) (big : 25≤padicValNat 2 n) (h13 : 13∣n)
    (mode : n.factorization 11%4=2) (ne2 : n.factorization 11≠2) : 541∣n := by
  by_contra miss
  exact closeSideLeaf0 D shape big h13 mode ne2 miss (side_cover D (shape.trans (by decide)) big h13)

theorem residual11923 {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (hit : 11923∣n) :
    S={11,17,19,53,79} ∧ 2048∣n.factorization 11 := by
  rcases D.shape with shape|shape
  · exact (no11923_of_41 D shape big h13 hit).elim
  refine ⟨shape, high_eleven_of_four D ?_⟩
  have ev := all_repeated_even D (show 11∈S by rw [shape];decide)
  by_contra no
  have oddHalf : n.factorization 11%4=2 := by omega
  by_cases e : n.factorization 11=2
  · have pp : Nat.Prime 11923 := by norm_num1
    have m : 11923∈ordinary n S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pp,hit,D.perfect.2.ne'⟩,by decide,outside_actual D (by decide)⟩
    have bad := ((second_supplier_is_373 D big h13 e).2.2 11923 m).mp (by decide)
    omega
  · exact fork_blocked D (b:=541) (c:=11923) (r:=271) (by norm_num1) (by decide) (by decide)
      (forced541_of_53_odd_half D shape big h13 oddHalf e) (by norm_num1) (by decide) (by decide) hit
      (by decide) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
end FiveNoFive
#print axioms FiveNoFive.residual11923
