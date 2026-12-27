import ArnicaQuotient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n F G q r : ℕ} {S P T W : Finset ℕ}

theorem arn_mono (P : Finset ℕ) (div : F∣G) : forest P F⊆forest P G := by
  intro q m
  obtain ⟨qm,r,rm,rd,path⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨qm,r,rm,rd.trans div,path⟩

theorem arn_cost_mono (S : Finset ℕ) (sub : T⊆W) : oddCost S T≤oddCost S W := by
  rw [cost_by_vertex S T,cost_by_vertex S W]
  exact sum_le_sum_of_subset sub

theorem arn_cap (cap : G*shiftProduct (forest P G)∣2*n) (div : F∣G) :
    F*shiftProduct (forest P F)∣2*n := by
  have step : shiftProduct (forest P F)∣shiftProduct (forest P G) :=
    prod_dvd_prod_of_subset _ _ (fun i : ℕ => i+1) (arn_mono P div)
  exact dvd_trans (mul_dvd_mul div step) cap

-- Replace the binary source in FiveBinaryDisjointForests with the
-- divisibility of the entire seed times all successors in its forest.
theorem arn_no_edge (D : Data n S) (cap : F*shiftProduct (forest (ordinary n S) F)∣2*n)
    (hit : q∣F) (m : r∈forest (ordinary n S) F) (ed : edge (ordinary n S) r q) : False := by
  obtain ⟨qm,q2,qs⟩ := mem_filter.mp ed.2.1
  have qp := Nat.prime_of_mem_primeFactors qm
  have dv : q∣shiftProduct (forest (ordinary n S) F) :=
    ed.2.2.trans (dvd_prod_of_mem (fun i : ℕ => i+1) m)
  have twice : q^2∣2*n := by rw [sq];exact (mul_dvd_mul hit dv).trans cap
  have co := (Nat.coprime_two_right.mpr (qp.odd_of_ne_two q2)).pow_left 2
  exact qs ((D.repeated q).mpr ⟨qp,q2,co.dvd_of_dvd_mul_left twice⟩)

theorem arn_disjoint (D : Data n S)
    (cap : (F*G)*shiftProduct (forest (ordinary n S) (F*G))∣2*n) (cop : F.Coprime G) :
    Disjoint (forest (ordinary n S) F) (forest (ordinary n S) G) := by
  have first := arn_mono (ordinary n S) (dvd_mul_right F G)
  have second := arn_mono (ordinary n S) (dvd_mul_left G F)
  apply disjoint_left.mpr
  intro q qm
  obtain ⟨qP,r,rm,rf,path⟩ := mem_filter.mp qm
  clear qm qP
  induction path with
  | refl =>
    intro other
    rcases seed_or_parent other with rg|⟨s,sm,child⟩
    · exact (Nat.prime_of_mem_primeFactors (mem_filter.mp rm).1).not_dvd_one (cop ▸ Nat.dvd_gcd rf rg)
    exact arn_no_edge D cap (rf.trans (dvd_mul_right F G)) (second sm) child
  | @tail x y prev step ih =>
    intro other
    rcases seed_or_parent other with hit|⟨s,sm,child⟩
    · have m : x∈forest (ordinary n S) F := mem_filter.mpr ⟨step.1,r,rm,rf,prev⟩
      exact arn_no_edge D cap (hit.trans (dvd_mul_left G F)) (first m) step
    have same : x=s := by
      by_contra ne
      obtain ⟨ym,y2,ys⟩ := mem_filter.mp step.2.1
      exact separated D (mem_filter.mp step.1).1 (mem_filter.mp child.1).1 ne
        (Nat.prime_of_mem_primeFactors ym) y2 ys
        (arn_shifted_dvd D step.1 step.2.2) (arn_shifted_dvd D child.1 child.2.2)
    exact ih (same ▸ sm)

theorem arn_sum (D : Data n S)
    (cap : (F*G)*shiftProduct (forest (ordinary n S) (F*G))∣2*n) (cop : F.Coprime G) :
    oddCost S (forest (ordinary n S) (F*G))=
      oddCost S (forest (ordinary n S) F)+oddCost S (forest (ordinary n S) G) := by
  have prime : ∀ p∈ordinary n S,p.Prime :=
    fun _ m => Nat.prime_of_mem_primeFactors (mem_filter.mp m).1
  rw [forest_union prime]
  simp only [cost_by_vertex S (forest (ordinary n S) F∪forest (ordinary n S) G),
    sum_union (arn_disjoint D cap cop),cost_by_vertex S (forest (ordinary n S) F),
    cost_by_vertex S (forest (ordinary n S) G)]

#print axioms arn_mono
#print axioms arn_cost_mono
#print axioms arn_cap
#print axioms arn_no_edge
#print axioms arn_disjoint
#print axioms arn_sum

end FiveSeedForest
