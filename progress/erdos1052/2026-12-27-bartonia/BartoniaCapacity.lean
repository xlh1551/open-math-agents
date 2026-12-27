import BartoniaDivide

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b : ℕ} {S : Finset ℕ}

structure BtoSeed (n : ℕ) (S : Finset ℕ) (f : ℕ) : Prop where
  child : ArnSeed n S f
  all : ∀ a : ℕ,a∣f → a%6=1
  sq : Squarefree (2^(5*f)+1)
  cap : btoH f*shiftProduct (forest (ordinary n S) (btoH f))∣2*n

theorem bto_monotone (D : Data n S) (seed : BtoSeed n S f) (div : a∣f) :
    btoH a∣btoH f :=
  bto_div D seed.child seed.sq (fun h => by have := seed.all 5 h;omega) div

theorem bto_restrict (D : Data n S) (seed : BtoSeed n S f) (div : a∣f) :
    BtoSeed n S a :=
  ⟨arn_restrict seed.child div,fun _ h => seed.all _ (h.trans div),
    seed.sq.squarefree_of_dvd (bto_lift seed.child.odd div),
    arn_cap seed.cap (bto_monotone D seed div)⟩

-- All descendants of any factor F of the successor remain below q.
theorem bto_whole {F : ℕ} (D : Data n S) (seed : ArnSeed n S t) (qp : (arnU t).Prime)
    (dv : F∣arnU t+1) (paid : 0<oddCost S {arnU t}) :
    let W := forest (ordinary n S) F
    F*shiftProduct W∣2*n ∧ 1+oddCost S W≤arnCost n S t := by
  intro W
  have qo := aph_ordinary D (by have := Nat.odd_iff.mp seed.odd;omega)
    seed.base.dvd seed.base.clean qp (arn_factor seed.odd)
  have sub : W⊆arnForest n S t := by
    intro r rm
    obtain ⟨ro,k,ko,kd,path⟩ := mem_filter.mp rm
    exact mem_filter.mpr ⟨ro,arnU t,qo,dvd_rfl,Relation.ReflTransGen.head ⟨qo,ko,kd.trans dv⟩ path⟩
  have own : arnU t∈arnForest n S t :=
    mem_filter.mpr ⟨qo,arnU t,qo,dvd_rfl,Relation.ReflTransGen.refl⟩
  have fresh : arnU t∉W := by
    intro m
    rcases seed_or_parent m with hit|⟨s,sm,ed⟩
    · exact arn_no_edge D seed.cap dvd_rfl own ⟨qo,qo,hit.trans dv⟩
    exact arn_no_edge D seed.cap dvd_rfl (sub sm) ed
  have inc := insert_subset own sub
  have div : shiftProduct (insert (arnU t) W)∣shiftProduct (arnForest n S t) :=
    prod_dvd_prod_of_subset _ _ (fun i : ℕ => i+1) inc
  have same : shiftProduct (insert (arnU t) W)=(arnU t+1)*shiftProduct W := prod_insert fresh
  rw [same] at div
  refine ⟨((mul_dvd_mul dv (dvd_refl (shiftProduct W))).trans div).trans
    ((dvd_mul_left _ (arnU t)).trans seed.cap),?_⟩
  apply le_trans _ (arn_cost_mono S inc)
  rw [cost_by_vertex S W,cost_by_vertex S (insert (arnU t) W),sum_insert fresh]
  omega

theorem bto_setup (D : Data n S) (seed : ArnSeed n S t) (split : t=5*f+2)
    (qp : (arnU t).Prime) (child : ArnSeed n S f) (all : ∀ a : ℕ,a∣f → a%6=1) :
    BtoSeed n S f ∧ 1+(arnCost n S f+btoCost n S f)≤arnCost n S t := by
  have sq := bto_square D seed split qp all
  have form : 2^(5*f)+1=33*(arnU f*btoH f) := by
    rw [bto_form D child,arn_identity child.odd]
    ring
  have price : arnU t+1=44*(arnU f*btoH f) := by
    have h := arn_identity seed.odd
    rw [show 2^t=2^(5*f)*2^2 by rw [split,pow_add]] at h
    omega
  have dv : arnU f*btoH f∣arnU t+1 := by rw [price];exact dvd_mul_left _ _
  have pay : 11∣arnU t+1 := by
    rw [price]
    exact dvd_mul_of_dvd_left (by decide : 11∣44) _
  obtain ⟨cap,le⟩ := bto_whole D seed qp dv (arc_paid D (bap_eleven D) pay)
  have small : Squarefree (arnU f*btoH f) :=
    sq.squarefree_of_dvd (by rw [form];exact dvd_mul_left _ _)
  rw [arn_sum D cap (Nat.coprime_of_squarefree_mul small)] at le
  exact ⟨⟨child,all,sq,arn_cap cap (dvd_mul_left _ _)⟩,le⟩

#print axioms bto_monotone
#print axioms bto_restrict
#print axioms bto_whole
#print axioms bto_setup

end FiveSeedForest
