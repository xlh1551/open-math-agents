import TenPrivate154FirstDiagonal
import TenGrouped154B1Rank
namespace TenPrivate154B1
open TenDual154 LinearMap Module
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
theorem first_certified : Function.Injective ((blockRestriction 1).comp (projectedParameters 1 directions)) :=
  first_diagonal_injective TenGrouped154B1.right_inv
theorem first_rank : finrank F (range actual.mulVecLin)=5508 := by
  rw [actual_matrix]
  exact TenGrouped154B1.private_rank
theorem first_projected_lower : 5508≤finrank F projectedPrivate := first_rank ▸ rank_in_chart
private theorem arithmetic (a b c : ℕ) (h : 5508≤a) (old : a+116715=b) (gain : c=b+161) : 122384≤c := by omega
theorem first_chart_lower : 122384≤finrank F ↥(oldSpace ⊔ range shared : Submodule F Ambient) :=
  arithmetic _ _ _ first_projected_lower private_decomposition TenPrimal154.exact_shared_gain
end TenPrivate154B1
#print axioms TenPrivate154B1.first_certified
#print axioms TenPrivate154B1.first_rank
#print axioms TenPrivate154B1.first_chart_lower
