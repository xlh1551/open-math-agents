import FiveRepeatedCanonicalPairedChainPacking

namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog Finset

noncomputable def fiveIndexPairedChainCount
    (n : ℕ) (S : Finset ℕ) (s t J K : ℕ) : ℕ := by
  classical
  exact ∑ j∈selectedFiveIndices n s J K,
    ((highPrimitiveRoots s j t).filter (fun q =>
      (shallowHighPayers n S t
        ((properRootPayers n S t q).filter (fun p => 1≤(p+1).factorization s))).Nonempty ∧
      canonicalStopExactTwo n S t q ∧ canonicalForkDirectAndDelayed n S t q (s^(K+1)))).card

/-- The repeated-source period is a lower bound for the logarithmic
root charge, even before crediting the prefix or the other child. -/
theorem repeated_paired_fork_period_le {s K : ℕ} (sTwo : 2≤s) :
    sourceBinaryPeriod s*s^K≤(2*repeatedPairedForkFloor s K-2).log2 := by
  let M := s^(K+1)
  let P := sourceBinaryPeriod s*s^K
  have mTwo : 2≤M := by
    change 2≤s^(K+1)
    rw [pow_succ]
    exact sTwo.trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  have pBound : 2^P≤2^P*(2*M-2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have floor : 2^P+1≤repeatedPairedForkFloor s K := by
    change 2^P+1≤(2^P*(2*M-2)+1)*(2*M-1)
    exact (Nat.add_le_add_right pBound 1).trans (Nat.le_mul_of_pos_right _ (by omega))
  have powPos : 0<(2:ℕ)^P := pow_pos (by decide) _
  apply (Nat.le_log2 (by omega)).mpr
  exact show 2^P≤2*repeatedPairedForkFloor s K-2 by omega

theorem paired_fork_charge_base_le {n s t q K : ℕ} {S : Finset ℕ}
    (hit : canonicalForkDirectAndDelayed n S t q (s^(K+1))) :
    (2*repeatedPairedForkFloor s K-2).log2≤canonicalPairedChainCharge n S s K t q := by
  classical
  unfold canonicalPairedChainCharge
  rw [if_pos hit]
  have le := Nat.le_mul_of_pos_left (2*repeatedPairedForkFloor s K-2)
    (pow_pos (by decide : 0<(2:ℕ)) (canonicalDoublingStop n S t q).2)
  simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) le)

theorem five_index_paired_chain_count_floor {n s t J K : ℕ} {S : Finset ℕ}
    (D : Data n S) (mode : 13∣n ∨ S={11,17,19,53,79}) (hs : s∈S)
    (Kle : K≤(n.factorization s).factorization s) (cut : 3≤t) :
    let e := n.factorization s
    let a := ordCompl[5] e
    let c := truncatedSourceExponent s K e
    (2*repeatedPairedForkFloor s K-2).log2*fiveIndexPairedChainCount n S s t J K≤
      (((s^e+1)*(s^(ordCompl[5] c)+1))/((s^a+1)*(s^c+1))).log2 := by
  classical
  intro e a c
  let M := s^(K+1)
  let I := selectedFiveIndices n s J K
  let Q := fun j => highPrimitiveRoots s j t
  let active := fun q => (shallowHighPayers n S t
      ((properRootPayers n S t q).filter (fun p => 1≤(p+1).factorization s))).Nonempty
  let R := fun j => (Q j).filter (fun q => active q ∧ canonicalStopExactTwo n S t q)
  let E := fun j => (Q j).filter (fun q =>
      active q ∧ canonicalStopExactTwo n S t q ∧ canonicalForkDirectAndDelayed n S t q M)
  let base := (2*repeatedPairedForkFloor s K-2).log2
  let charge := fun j q => max (canonicalExactForkFullIndexHeight n S t q j M)
    (canonicalPairedChainCharge n S s K t q)
  have cutCount : fiveIndexPairedChainCount n S s t J K=∑ j∈I,(E j).card := by
    unfold fiveIndexPairedChainCount
    apply sum_congr rfl
    intro j _
    rfl
  let cap := (((s^e+1)*(s^(ordCompl[5] c)+1))/((s^a+1)*(s^c+1))).log2
  have pack : (∑ j∈I, ∑ q∈R j,charge j q)≤cap :=
    by
      have h := five_index_exact_fork_paired_chain_packing (t:=t) (J:=J) D mode hs Kle cut
      have same (j : ℕ) : @Finset.filter ℕ (fun q => active q ∧ canonicalStopExactTwo n S t q)
          (fun _ => Classical.propDecidable _) (Q j)=R j := by
        ext q
        simp only [R,mem_filter]
      change (∑ j∈I,∑ q∈@Finset.filter ℕ (fun q => active q ∧ canonicalStopExactTwo n S t q)
        (fun _ => Classical.propDecidable _) (Q j),charge j q)≤cap at h
      rw [sum_congr rfl (fun j _ => sum_congr (same j) (fun _ _ => rfl))] at h
      exact h
  rw [cutCount,mul_sum]
  refine (sum_le_sum (s:=I) fun j _ => ?_).trans pack
  have inside : E j⊆R j := by
    intro q hq
    obtain ⟨root,pay,exactTwo,_⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨root,pay,exactTwo⟩
  have constant : base*(E j).card=∑ _∈E j,base := by simp [Nat.mul_comm]
  change base*(E j).card≤∑ q∈R j,charge j q
  rw [constant]
  refine (sum_le_sum (fun q hq => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => Nat.zero_le _))
  exact (paired_fork_charge_base_le (mem_filter.mp hq).2.2.2).trans (le_max_right _ _)

theorem five_index_paired_chain_count_bound {n s t J K : ℕ} {S : Finset ℕ}
    (D : Data n S) (mode : 13∣n ∨ S={11,17,19,53,79}) (hs : s∈S)
    (Kle : K≤(n.factorization s).factorization s) (cut : 3≤t) :
    let e := n.factorization s
    let a := ordCompl[5] e
    let c := truncatedSourceExponent s K e
    let h := (((s^e+1)*(s^(ordCompl[5] c)+1))/((s^a+1)*(s^c+1))).log2
    fiveIndexPairedChainCount n S s t J K≤h/(sourceBinaryPeriod s*s^K) := by
  intro e a c h
  have sTwo := ((D.repeated s).mp hs).1.two_le
  have period := (repeated_source_binary_order_seed D hs).1
  have positive : 0<sourceBinaryPeriod s*s^K := Nat.mul_pos period (pow_pos (by omega) _)
  apply (Nat.le_div_iff_mul_le positive).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (repeated_paired_fork_period_le sTwo)).trans
    (five_index_paired_chain_count_floor D mode hs Kle cut)

theorem five_index_paired_chain_count_eq_zero {n s t J K : ℕ} {S : Finset ℕ}
    (D : Data n S) (mode : 13∣n ∨ S={11,17,19,53,79}) (hs : s∈S)
    (Kle : K≤(n.factorization s).factorization s) (cut : 3≤t) :
    let e := n.factorization s
    let a := ordCompl[5] e
    let c := truncatedSourceExponent s K e
    let h := (((s^e+1)*(s^(ordCompl[5] c)+1))/((s^a+1)*(s^c+1))).log2
    h<sourceBinaryPeriod s*s^K → fiveIndexPairedChainCount n S s t J K=0 := by
  intro e a c h short
  have count := five_index_paired_chain_count_bound (t:=t) (J:=J) D mode hs Kle cut
  change _≤h/(sourceBinaryPeriod s*s^K) at count
  rw [Nat.div_eq_of_lt short] at count
  exact Nat.eq_zero_of_le_zero count

/-- Two paying endpoints below clean chains each impose a
depth-scaled lower bound on the corresponding child. -/
theorem two_delayed_child_product_floor {M v w r z a b : ℕ}
    (modOdd : Odd M) (rOdd : Odd r) (zOdd : Odd z) (rLarge : 1<r) (zLarge : 1<z)
    (first : v-1=2^a*(r-1)) (second : w-1=2^b*(z-1))
    (paidR : M∣r+1) (paidZ : M∣z+1) :
    (2^a*(2*M-2)+1)*(2^b*(2*M-2)+1)≤v*w := by
  have shifted {x : ℕ} (pay : M∣x+1) : (x:ZMod M)=-1 := by
    have zero := (ZMod.natCast_eq_zero_iff (x+1) M).mpr pay
    rw [Nat.cast_add,Nat.cast_one] at zero
    exact eq_neg_of_add_eq_zero_left zero
  have child {x y d : ℕ} (oddY : Odd y) (largeY : 1<y)
      (path : x-1=2^d*(y-1)) (pay : M∣y+1) : 2^d*(2*M-2)+1≤x := by
    have low := odd_signed_value_lower_bound modOdd oddY largeY (Or.inr (shifted pay))
    have scaled := Nat.mul_le_mul_left (2^d) (show 2*M-2≤y-1 by omega)
    rw [←path] at scaled
    have positive : 0<2^d*(y-1) := Nat.mul_pos (pow_pos (by decide : 0<(2:ℕ)) _) (by omega)
    omega
  exact Nat.mul_le_mul (child rOdd rLarge first paidR) (child zOdd zLarge second paidZ)

#print axioms repeated_paired_fork_period_le
#print axioms five_index_paired_chain_count_floor
#print axioms five_index_paired_chain_count_bound
#print axioms five_index_paired_chain_count_eq_zero
#print axioms two_delayed_child_product_floor

end FiveSeedForest
