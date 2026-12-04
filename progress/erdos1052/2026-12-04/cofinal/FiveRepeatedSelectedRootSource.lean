import FiveRepeatedSelectedRootDyadic

namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog Finset

noncomputable def fiveIndexPayingRootCount (n : ℕ) (S : Finset ℕ) (s t J K : ℕ) : ℕ :=
  ∑ j∈selectedFiveIndices n s J K,
    ((highPrimitiveRoots s j t).filter (fun q =>
      0<∑ p∈properRootPayers n S t q,(p+1).factorization s)).card

/-- Each selected root with positive proper-descendant source
payment saves one bit in the summed source bound. -/
theorem five_index_source_log_budget {n s t J K : ℕ} {S : Finset ℕ}
    (D : Data n S) (mode : 13∣n ∨ S={11,17,19,53,79}) (hs : s∈S) (cut : 79≤t) :
    s.log2*fiveIndexDescendantPayment n S s t J K s+
      fiveIndexPayingRootCount n S s t J K≤fiveIndexRootLogHeight n s t J K := by
  classical
  let I := selectedFiveIndices n s J K
  let Q := fun j => highPrimitiveRoots s j t
  let pay := fun q => ∑ p∈properRootPayers n S t q,(p+1).factorization s
  have each (j : ℕ) (hj : j∈I) (q : ℕ) (hq : q∈Q j) :
      s.log2*pay q+(if 0<pay q then 1 else 0)≤(q-1).log2 := by
    by_cases positive : 0<pay q
    · obtain ⟨inside,source,_,_,five⟩ := mem_filter.mp hj
      obtain ⟨root,above⟩ := mem_filter.mp hq
      obtain ⟨p,member,paid⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : pay q≠0)
      obtain ⟨_,_,_,_,cap⟩ :=
        repeated_first_large_branch_log_budget D mode hs inside five source root above cut
          member (Nat.pos_of_ne_zero paid)
      rw [if_pos positive,Nat.mul_comm]
      exact (Nat.add_le_add_right (Nat.le_add_right _ _) 1).trans cap
    · have zero : pay q=0 := by omega
      simp [zero]
  have summed := sum_le_sum (s:=I) (fun j hj => sum_le_sum (s:=Q j) (each j hj))
  rw [five_index_payment_by_root D mode hs]
  unfold fiveIndexPayingRootCount fiveIndexRootLogHeight
  change s.log2*(∑ j∈I,∑ q∈Q j,pay q)+
    (∑ j∈I,((Q j).filter (fun q => 0<pay q)).card)≤_
  have count (j : ℕ) : (∑ q∈Q j,if 0<pay q then (1:ℕ) else 0)=
      ((Q j).filter (fun q => 0<pay q)).card := by
    rw [card_eq_sum_ones,sum_filter]
  simpa only [sum_add_distrib,←mul_sum,count,I,Q] using summed

/-- The selected primitive roots are distinct factors of the source
factor, so their total logarithmic height fits within its logarithm. -/
theorem five_index_root_height_le_source_log {n s t J K : ℕ} {S : Finset ℕ}
    (D : Data n S) (mode : 13∣n ∨ S={11,17,19,53,79}) (hs : s∈S) :
    fiveIndexRootLogHeight n s t J K≤(sourceFactor n s).log2 := by
  classical
  let I := selectedFiveIndices n s J K
  let Q := fun j => highPrimitiveRoots s j t
  have dis : Set.PairwiseDisjoint (I:Set ℕ) Q := by
    intro i hi j hj different
    apply disjoint_left.mpr
    intro q qi qj
    obtain ⟨q2,qm⟩ := mem_erase.mp (mem_filter.mp qi).1
    have qn := (mem_erase.mp (mem_filter.mp qj).1).2
    have qp := Nat.prime_of_mem_primeFactors qm
    have oi := repeated_plusBlock_root_order D mode hs (mem_filter.mp hi).1
      qp q2 (Nat.dvd_of_mem_primeFactors qm)
    have oj := repeated_plusBlock_root_order D mode hs (mem_filter.mp hj).1
      qp q2 (Nat.dvd_of_mem_primeFactors qn)
    exact different (oi.symm.trans oj)
  let R := I.biUnion Q
  have positive : 0<sourceFactor n s := by unfold sourceFactor; positivity
  have incl : R⊆(sourceFactor n s).primeFactors := by
    intro q hq
    obtain ⟨j,hj,qRoot⟩ := mem_biUnion.mp hq
    have qm := (mem_erase.mp (mem_filter.mp qRoot).1).2
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors qm,
      (Nat.dvd_of_mem_primeFactors qm).trans (repeated_plusBlock_dvd_source D hs (mem_filter.mp hj).1),
      positive.ne'⟩
  have div : (∏ q∈R,q)∣sourceFactor n s :=
    (prod_dvd_prod_of_subset _ _ id incl).trans (Nat.prod_primeFactors_dvd _)
  have height : fiveIndexRootLogHeight n s t J K=∑ q∈R,(q-1).log2 :=
    (sum_biUnion dis).symm
  rw [height]
  apply (Nat.le_log2 positive.ne').mpr
  rw [←prod_pow_eq_pow_sum]
  apply le_trans _ (Nat.le_of_dvd positive div)
  apply prod_le_prod'
  intro q hq
  have qp := Nat.prime_of_mem_primeFactors (incl hq)
  exact (Nat.log2_self_le (by have := qp.two_le; omega)).trans (Nat.sub_le _ _)

#print axioms five_index_source_log_budget
#print axioms five_index_root_height_le_source_log

end FiveSeedForest
