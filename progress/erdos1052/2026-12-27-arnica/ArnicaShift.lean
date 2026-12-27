import ArnicaCost

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t f : ℕ} {S : Finset ℕ}

theorem arn_shift_sub (D : Data n S) (seed : ArnSeed n S t) (qp : (arnU t).Prime)
    (dv : arnU f∣arnU t+1) :
    insert (arnU t) (arnForest n S f)⊆arnForest n S t ∧ arnU t∉arnForest n S f := by
  have qo := aph_ordinary D (by have := Nat.odd_iff.mp seed.odd;omega)
    seed.base.dvd seed.base.clean qp (arn_factor seed.odd)
  have sub : arnForest n S f⊆arnForest n S t := by
    intro r rm
    obtain ⟨ro,k,ko,kd,path⟩ := mem_filter.mp rm
    exact mem_filter.mpr ⟨ro,arnU t,qo,dvd_rfl,Relation.ReflTransGen.head ⟨qo,ko,kd.trans dv⟩ path⟩
  have own : arnU t∈arnForest n S t :=
    mem_filter.mpr ⟨qo,arnU t,qo,dvd_rfl,Relation.ReflTransGen.refl⟩
  refine ⟨insert_subset own sub,?_⟩
  intro m
  rcases seed_or_parent m with hit|⟨s,sm,ed⟩
  · exact arn_no_edge D seed.cap dvd_rfl own ⟨qo,qo,hit.trans dv⟩
  exact arn_no_edge D seed.cap dvd_rfl (sub sm) ed

theorem arn_shift (D : Data n S) (seed : ArnSeed n S t) (qp : (arnU t).Prime)
    (paid : 0<oddCost S {arnU t}) (child : AphSeed n S f) (of' : Odd f)
    (split : t=5*f+2) : ArnSeed n S f ∧ arnCost n S f<arnCost n S t := by
  have dv : arnU f∣arnU t+1 := by
    have hit := aph_child (arn_identity seed.odd) split
      ((by decide : Odd (5:ℕ)).mul of') (dvd_mul_left f 5)
    rw [arn_identity of'] at hit
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) hit
  obtain ⟨sub,fresh⟩ := arn_shift_sub D seed qp dv
  have div : shiftProduct (insert (arnU t) (arnForest n S f))∣shiftProduct (arnForest n S t) :=
    prod_dvd_prod_of_subset _ _ (fun i : ℕ => i+1) sub
  have same : shiftProduct (insert (arnU t) (arnForest n S f))=
      (arnU t+1)*shiftProduct (arnForest n S f) := prod_insert fresh
  rw [same] at div
  have cap := ((mul_dvd_mul dv (dvd_refl (shiftProduct (arnForest n S f)))).trans div).trans
    ((dvd_mul_left _ (arnU t)).trans seed.cap)
  refine ⟨⟨child,of',cap⟩,?_⟩
  apply lt_of_lt_of_le _ (arn_cost_mono S sub)
  unfold arnCost
  rw [cost_by_vertex S (arnForest n S f),cost_by_vertex S (insert (arnU t) (arnForest n S f)),
    sum_insert fresh]
  omega

theorem arn_branch (D : Data n S) (seed : ArnSeed n S t) (big : 13≤t)
    (res : t%6=1) (qp : (arnU t).Prime) :
    ∃ f : ℕ,t=5*f+2 ∧ 3≤f ∧ ¬7∣f ∧ (∀ a : ℕ,a∣f → a%6=1) ∧
      ArnSeed n S f ∧ arnCost n S f<arnCost n S t := by
  obtain ⟨_,paid,f,split,low,fr,seven,all,child,_⟩ :=
    arc_branch D seed.base big res qp (arn_identity seed.odd)
  exact ⟨f,split,low,seven,all,arn_shift D seed qp paid child (Nat.odd_iff.mpr (by omega)) split⟩

#print axioms arn_shift_sub
#print axioms arn_shift
#print axioms arn_branch

end FiveSeedForest
