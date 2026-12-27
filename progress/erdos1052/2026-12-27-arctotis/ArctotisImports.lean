import AphelandraComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


-- Extracted from FiveSourcePartition, AnchorPattern, FiveCompleteBranchBudget,
-- HueCount and BasinFold for the portable dependency set.
def sourceFactor (n s : ℕ) := 1+s^n.factorization s
noncomputable def sourceForest (n : ℕ) (S : Finset ℕ) (s : ℕ) := forest (ordinary n S) (sourceFactor n s)
noncomputable def anchorForest (n : ℕ) (S : Finset ℕ) := (sourceForest n S 2).erase 3
def ordinaryChildren (P : Finset ℕ) (p : ℕ) : Finset ℕ := P.filter (fun q => q ∣ p + 1)
def branchCost (p : ℕ) : ℕ := padicValNat 2 (p + 1)
def hueMersenne (V : Finset ℕ) := V.filter fun p => p+1=2^branchCost p
def basinRoots (V : Finset ℕ) := V \ V.biUnion (ordinaryChildren V)

theorem ordinary_children_disjoint {n : ℕ} {S : Finset ℕ} (D : Data n S)
    {P : Finset ℕ} (sub : P ⊆ ordinary n S) :
    Set.PairwiseDisjoint (↑P) (ordinaryChildren P) := by
  have ordinaryPrime (p : ℕ) (pm : p ∈ P) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp (sub pm)).1
  have shiftSimple (p : ℕ) (pm : p ∈ P) : 1 + p ^ n.factorization p = p + 1 := by
    obtain ⟨pn, pTwo, pS⟩ := mem_filter.mp (sub pm)
    rw [simple D (ordinaryPrime p pm) pTwo (Nat.dvd_of_mem_primeFactors pn) pS, pow_one, Nat.add_comm]
  intro p pm r rm ne
  apply Finset.disjoint_left.mpr
  intro q qp qr
  obtain ⟨qm, left⟩ := mem_filter.mp qp
  have right := (mem_filter.mp qr).2
  obtain ⟨_, qTwo, qS⟩ := mem_filter.mp (sub qm)
  have pm' := (mem_filter.mp (sub pm)).1
  have rm' := (mem_filter.mp (sub rm)).1
  apply separated D pm' rm' ne (ordinaryPrime q qm) qTwo qS
  · simpa only [shiftSimple p pm] using left
  · simpa only [shiftSimple r rm] using right

-- Adapt FiveBinaryTerminalPayments. Unfold by conversion to keep the
-- generated declarations identical under both sets of imports.
theorem singleton_charge (r s : ℕ) : charge {r} s=(r+1).factorization s := by
  change (∏ p∈({r} : Finset ℕ),(p+1)).factorization s=(r+1).factorization s
  rw [prod_singleton]

theorem cost_by_vertex (S T : Finset ℕ) : oddCost S T=∑r∈T,oddCost S {r} := by
  unfold oddCost
  rw [sum_comm (s:=T) (t:=S)]
  apply sum_congr rfl
  intro s _
  simp_rw [singleton_charge]
  exact Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r)

-- From BasinFold and CanopySplit.
theorem basin_inside (V : Finset ℕ) : V.biUnion (ordinaryChildren V) ⊆ V := by
  intro y hy
  obtain ⟨p,_,hm⟩ := mem_biUnion.mp hy
  exact (mem_filter.mp hm).1

theorem canopy_seed (n : ℕ) : sourceFactor n 2=2^(padicValNat 2 n)+1 := by
  rw [sourceFactor,Nat.factorization_def n Nat.prime_two,Nat.add_comm]


#print axioms ordinary_children_disjoint
#print axioms singleton_charge
#print axioms cost_by_vertex
#print axioms basin_inside
#print axioms canopy_seed

end FiveSeedForest
