import TenDual154ChartTangent
import TenPrivate154BlockLayout
import TenBlockGeometry

namespace TenDual154
open FriedlandRegularGrowth.CriticalTensor LinearMap
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

/-- The concrete binary column space gives the required complex tangent witness. -/
theorem width_anchor_of_top (h : oldSpace⊔range shared=⊤) : Spans 10 154 155 753 := by
  apply TenBlockGeometry.swap_last
  refine ⟨(fun p i => (TensorCurriedChart.lift (fun t : Fin 753 => px t.val) p i : ℂ)),
    (fun p j => (TensorCurriedChart.lift chartY p j : ℂ)),
    (fun p k => (TensorCurriedChart.lift (fun t : Fin 753 => pz t.val) p k : ℂ)),?_⟩
  exact TensorCurriedChart.spans_complex _ _ _ (chart_surjective h)

theorem width_anchor_of_diagonals (dir : ∀g,BlockP g→X×Z)
    (checked : ∀g,Function.Injective ((blockRestriction g).comp (projectedParameters g (dir g)))) :
    Spans 10 154 155 753 :=
  width_anchor_of_top (full_from_diagonal dir checked)
end TenDual154
#print axioms TenDual154.width_anchor_of_top
#print axioms TenDual154.width_anchor_of_diagonals
