import Mathlib.LinearAlgebra.Quotient.Basic

/-! Assemble local tangent directions on disjoint coordinate blocks and shared
directions which act on every block. The index and the local dimensions may vary. -/
namespace TensorSharedResidual
open Function LinearMap
variable {K G C : Type} [Field K] [AddCommGroup C] [Module K C]
  {L Y E : G→Type} [∀g,AddCommGroup (L g)] [∀g,Module K (L g)]
  [∀g,AddCommGroup (Y g)] [∀g,Module K (Y g)]
  [∀g,AddCommGroup (E g)] [∀g,Module K (E g)]

theorem assemble (F : ∀g,L g→ₗ[K]Y g) (H : ∀g,C→ₗ[K]Y g) (R : ∀g,Y g→ₗ[K]E g)
    (exactness : ∀g,ker (R g)≤range (F g))
    (span : Surjective (fun c g => R g (H g c))) :
    Surjective (fun p : ((g : G)→L g) × C => fun g => F g (p.1 g)+H g p.2) := by
  intro T
  obtain ⟨c,hc⟩ := span (fun g => R g (T g))
  have pre (g : G) : ∃l,F g l=T g-H g c := by
    apply exactness g
    rw [mem_ker,map_sub,sub_eq_zero]
    exact (congrFun hc g).symm
  choose l hl using pre
  exact ⟨(l,c),funext (fun g => by simp [hl g])⟩

theorem quotient_criterion (F : ∀g,L g→ₗ[K]Y g) (H : ∀g,C→ₗ[K]Y g) :
    Surjective (fun p : ((g : G)→L g) × C => fun g => F g (p.1 g)+H g p.2) ↔
      Surjective (fun c g => (range (F g)).mkQ (H g c)) := by
  constructor
  · intro onto T
    choose y hy using fun g => (range (F g)).mkQ_surjective (T g)
    obtain ⟨⟨l,c⟩,eq⟩ := onto y
    refine ⟨c,funext (fun g => ?_)⟩
    have e := congrArg (range (F g)).mkQ (congrFun eq g)
    have zero : (range (F g)).mkQ (F g (l g))=0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨l g,rfl⟩
    simpa only [map_add,zero,zero_add,hy] using e
  · apply assemble F H (fun g => (range (F g)).mkQ)
    intro g
    rw [Submodule.ker_mkQ]
end TensorSharedResidual
#print axioms TensorSharedResidual.assemble
#print axioms TensorSharedResidual.quotient_criterion
