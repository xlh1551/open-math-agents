import BouvardiaStrict

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b F q r z : ℕ} {S T : Finset ℕ}

theorem bov_setup (D : Data n S) (seed : ArnSeed n S t) (split : t=5*f+2)
    (qp : (arnU t).Prime) (child : ArnSeed n S f) (all : ∀ a : ℕ,a∣f → a%6=1) :
    BtoSeed n S f ∧ 1+(bovU n S f+bovH n S f)≤bovU n S t := by
  obtain ⟨sibling,paid⟩ := bto_setup D seed split qp child all
  have form : 2^(5*f)+1=33*(arnU f*btoH f) := by
    rw [bto_form D child,arn_identity child.odd]
    ring
  have price : arnU t+1=44*(arnU f*btoH f) := by
    have h := arn_identity seed.odd
    rw [show 2^t=2^(5*f)*2^2 by rw [split,pow_add]] at h
    omega
  have dv : arnU f*btoH f∣arnU t+1 := by rw [price];exact dvd_mul_left _ _
  have pay : 11∣arnU t+1 := by rw [price];exact dvd_mul_of_dvd_left (by decide : 11∣44) _
  have cap := (bto_whole D seed qp dv (arc_paid D (bap_eleven D) pay)).1
  have small : Squarefree (arnU f*btoH f) :=
    sibling.sq.squarefree_of_dvd (by rw [form];exact dvd_mul_left _ _)
  have qo := aph_ordinary D (by omega : 0<t) seed.base.dvd seed.base.clean qp (arn_factor seed.odd)
  have sub : forest (ordinary n S) (arnU f*btoH f)⊆arnForest n S t := by
    intro v vm
    obtain ⟨vo,k,ko,kd,path⟩ := mem_filter.mp vm
    exact mem_filter.mpr ⟨vo,arnU t,qo,dvd_rfl,Relation.ReflTransGen.head ⟨qo,ko,kd.trans dv⟩ path⟩
  have marks := bov_mono sub
  rw [bov_add D cap (Nat.coprime_of_squarefree_mul small)] at marks
  change bovMark (arnForest n S f)+bovMark (forest (ordinary n S) (btoH f))≤
    bovMark (arnForest n S t) at marks
  refine ⟨sibling,?_⟩
  unfold bovU bovH
  omega

#print axioms bov_setup

end FiveSeedForest
