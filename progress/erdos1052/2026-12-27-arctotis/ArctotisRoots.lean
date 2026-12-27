import ArctotisBudget

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p f q : ℕ} {S : Finset ℕ}

theorem arc_inside (seed : AphSeed n S f) (pp : p.Prime) (ne : p≠3)
    (hit : p∣2^f+1) : p∈anchorForest n S := by
  apply mem_erase.mpr
  refine ⟨ne,?_⟩
  unfold sourceForest
  rw [canopy_seed]
  exact seed.inside p pp hit

-- BrookSeed.brook_seed using the inclusion carried by AphSeed.
theorem arc_root (D : Data n S) (pp : p.Prime) (ne : p≠3)
    (hit : p∣2^padicValNat 2 n+1) : p∈basinRoots (anchorForest n S) := by
  have pv := arc_inside (aph_initial D) pp ne hit
  have po := arc_ordinary n S pv
  have dv : p∣sourceFactor n 2 := by rw [canopy_seed];exact hit
  refine mem_sdiff.mpr ⟨pv,?_⟩
  intro outside
  obtain ⟨q,qm,child⟩ := mem_biUnion.mp outside
  have qo := arc_ordinary n S qm
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect D.perfect,
      D.perfect.2.ne'⟩
  obtain ⟨qn,q2,qs⟩ := mem_filter.mp qo
  obtain ⟨_,p2,ps⟩ := mem_filter.mp po
  apply separated D two qn q2.symm pp p2 ps dv
  rw [simple D (Nat.prime_of_mem_primeFactors qn) q2 (Nat.dvd_of_mem_primeFactors qn) qs,
    pow_one,Nat.add_comm 1]
  exact (mem_filter.mp child).2

theorem arc_roots (D : Data n S) :
    ((2^padicValNat 2 n+1 : ℕ).primeFactors.erase 3)⊆basinRoots (anchorForest n S) := by
  intro p hp
  obtain ⟨ne,m⟩ := mem_erase.mp hp
  exact arc_root D (Nat.prime_of_mem_primeFactors m) ne (Nat.dvd_of_mem_primeFactors m)

theorem arc_shifts (seed : AphSeed n S f) (dv : 2^f+1∣3*(q+1)) :
    ((2^f+1 : ℕ).primeFactors.erase 3)⊆ordinaryChildren (anchorForest n S) q := by
  intro p hp
  obtain ⟨ne,m⟩ := mem_erase.mp hp
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp m
  have step := (pp.dvd_mul.mp (pd.trans dv)).resolve_left
    (fun hit => ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp hit))
  exact mem_filter.mpr ⟨arc_inside seed pp ne pd,step⟩

#print axioms arc_inside
#print axioms arc_root
#print axioms arc_roots
#print axioms arc_shifts

end FiveSeedForest
