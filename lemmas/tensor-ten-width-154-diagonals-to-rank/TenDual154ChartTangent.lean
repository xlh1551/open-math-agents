import TensorCurriedChart
import TenDual154OldSpace
import TenDual154FinalPoint
namespace TenDual154
open TensorCurriedChart Finset LinearMap Function
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

noncomputable def chartY (p : Fin 753) := if p.val<752 then middlePoint p.val else sharedMiddle
noncomputable def chartMap := TensorCurriedChart.jac (fun p : Fin 753 => px p.val) chartY (fun p => pz p.val)

private theorem private_first (p : Fin 752) (x : X) : tensor x (middlePoint p.val) (pz p.val)∈range chartMap := by
  let t : Fin 753:=⟨p.val,by omega⟩
  have h:=first_mem (fun p : Fin 753 => px p.val) chartY (fun p => pz p.val) t x
  have eqY : chartY t=middlePoint p.val := if_pos p.isLt
  rw [eqY] at h
  exact h

private theorem private_last (p : Fin 752) (z : Z) : tensor (px p.val) (middlePoint p.val) z∈range chartMap := by
  let t : Fin 753:=⟨p.val,by omega⟩
  have h:=last_mem (fun p : Fin 753 => px p.val) chartY (fun p => pz p.val) t z
  have eqY : chartY t=middlePoint p.val := if_pos p.isLt
  rw [eqY] at h
  exact h

theorem old_in_chart : oldSpace≤range chartMap := by
  apply Submodule.span_le.mpr
  intro v hv
  rcases hv with ⟨p,y⟩|⟨p,x⟩|⟨p,z⟩
  · exact middle_mem (fun p : Fin 753 => px p.val) chartY (fun p => pz p.val) p y
  · exact private_first p x
  · exact private_last p z

private theorem shared_column_in_chart (t : Fin 162) : sharedColumn t∈range chartMap := by
  let p : Fin 753:=⟨752,by decide⟩
  have rep:=actual_shared_direction t
  by_cases lt : t.val<9
  · rw [if_pos lt] at rep
    rw [rep]
    have h:=first_mem (fun p : Fin 753 => px p.val) chartY (fun p => pz p.val) p (unit (ix t))
    exact h
  · rw [if_neg lt] at rep
    rw [rep]
    have h:=last_mem (fun p : Fin 753 => px p.val) chartY (fun p => pz p.val) p (unit (kz t))
    exact h

theorem shared_in_chart : range shared≤range chartMap := by
  rintro _ ⟨u,rfl⟩
  simp only [shared,LinearMap.sum_apply,smulRight_apply,proj_apply]
  apply Submodule.sum_mem
  intro t _
  exact Submodule.smul_mem _ _ (shared_column_in_chart t)

theorem chart_surjective (top : oldSpace⊔range shared=⊤) : Surjective chartMap := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [←top]
  exact sup_le old_in_chart shared_in_chart
end TenDual154
#print axioms TenDual154.chart_surjective
