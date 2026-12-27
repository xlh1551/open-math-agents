import BaptisiaPrice

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t q r f : ℕ} {S : Finset ℕ}

theorem bap_charge (D : Data n S) (seed : ArnSeed n S t) (child : ArnSeed n S f)
    (qp : (arnU t).Prime) (low : 3≤f) (split : t=5*f+2) :
    arnCost n S f+2≤arnCost n S t := by
  have eq := arn_identity seed.odd
  obtain ⟨r,rp,mod,both,hit⟩ := bap_witness D child low split eq
  have dv := (dvd_mul_left (arnU f) r).trans hit
  obtain ⟨sub,fresh⟩ := arn_shift_sub D seed qp dv
  by_cases rs : r∈S
  · have paid := bap_double D rs both
    apply le_trans _ (arn_cost_mono S sub)
    unfold arnCost
    rw [cost_by_vertex S (arnForest n S f),cost_by_vertex S (insert (arnU t) (arnForest n S f)),
      sum_insert fresh]
    omega
  have own := sub (mem_insert_self ..)
  have qo : arnU t∈ordinary n S := (mem_filter.mp own).1
  have rd := (dvd_mul_right r (arnU f)).trans hit
  obtain ⟨ro,paid⟩ := bap_supply D qo rp mod rs rd
  have price := arc_paid D (bap_eleven D) ((dvd_mul_right 11 r).trans both)
  have out := bap_out D qo fresh rp (by omega) rs hit
  have lt := asc_step qp (mem_filter.mp qo).2.1 rp (by omega) rd
  have rm : r∈arnForest n S t :=
    mem_filter.mpr ⟨ro,arnU t,qo,dvd_rfl,
      Relation.ReflTransGen.head ⟨qo,ro,rd⟩ Relation.ReflTransGen.refl⟩
  have free : r∉insert (arnU t) (arnForest n S f) :=
    fun m => (mem_insert.mp m).elim lt.ne out
  apply le_trans _ (arn_cost_mono S (insert_subset rm sub))
  unfold arnCost
  rw [cost_by_vertex S (arnForest n S f),
    cost_by_vertex S (insert r (insert (arnU t) (arnForest n S f))),
    sum_insert free,sum_insert fresh]
  omega

theorem bap_branch (D : Data n S) (seed : ArnSeed n S t) (big : 13≤t)
    (res : t%6=1) (qp : (arnU t).Prime) :
    ∃ f : ℕ,t=5*f+2 ∧ 3≤f ∧ ¬7∣f ∧ (∀ a : ℕ,a∣f → a%6=1) ∧
      ArnSeed n S f ∧ arnCost n S f+2≤arnCost n S t := by
  obtain ⟨f,split,low,seven,all,child,_⟩ := arn_branch D seed big res qp
  exact ⟨f,split,low,seven,all,child,bap_charge D seed child qp low split⟩

#print axioms bap_charge
#print axioms bap_branch

end FiveSeedForest
