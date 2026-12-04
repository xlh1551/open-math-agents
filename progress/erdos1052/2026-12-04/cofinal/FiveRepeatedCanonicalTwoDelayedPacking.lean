import FiveRepeatedCanonicalPairedChainCount

namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog Finset

/-- The two children can be ordered by the lengths of their
positive multiplier-two paths to full-modulus payers. -/
def canonicalForkTwoDelayed
    (n : ℕ) (S : Finset ℕ) (t q M : ℕ) (equalDepth : Bool) : Prop :=
  ∃ v w r z a b : ℕ, v≠w ∧
    highOrdinaryChildren n S t (canonicalDoublingStop n S t q).1={v,w} ∧
    r∈supplierLayer (multiplierTwoChildren n S t) v a ∧
    z∈supplierLayer (multiplierTwoChildren n S t) w b ∧
    0<a ∧ a≤b ∧ (equalDepth=true → a=b) ∧ M∣r+1 ∧ M∣z+1

def twoDelayedForkFloor (s K : ℕ) (equalDepth : Bool) : ℕ :=
  let M := s^(K+1)
  let P := sourceBinaryPeriod s*s^K
  if equalDepth then (2^P*(2*M-2)+1)^2
  else (2*(2*M-2)+1)*(2^M.log2*(2*M-2)+1)

theorem two_delayed_certified_floor {n s K v w r z a b : ℕ} {S : Finset ℕ}
    (D : Data n S) (hs : s∈S) (equalDepth : Bool) (equal : equalDepth=true → a=b)
    (rOdd : Odd r) (zOdd : Odd z) (rLarge : 1<r) (zLarge : 1<z)
    (vPos : 1≤v) (wPos : 1≤w) (aPos : 0<a) (ordered : a≤b)
    (first : v-1=2^a*(r-1)) (second : w-1=2^b*(z-1))
    (product : s^(K+1)∣v*w-1) (paidR : s^(K+1)∣r+1) (paidZ : s^(K+1)∣z+1) :
    twoDelayedForkFloor s K equalDepth≤v*w := by
  let M := s^(K+1)
  let P := sourceBinaryPeriod s*s^K
  obtain ⟨sp,s2,_⟩ := (D.repeated s).mp hs
  have oddMod : Odd M := (sp.odd_of_ne_two s2).pow
  have nz : M≠0 := pow_ne_zero _ sp.ne_zero
  have res := two_child_both_payment_chains (by omega : 1≤r) (by omega : 1≤z) vPos wPos
    (Nat.mul_pos (by omega) (by omega)) first second product paidR paidZ
  have low := two_delayed_child_product_floor oddMod rOdd zOdd rLarge zLarge first second paidR paidZ
  have mono {i j : ℕ} (le : i≤j) :
      2^i*(2*M-2)+1≤2^j*(2*M-2)+1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)) 1
  cases equalDepth with
  | false =>
    have mLt := two_child_deeper_chain_length oddMod ordered (by omega) res
    have deep : M.log2≤b := Nat.le_of_lt_succ ((Nat.log2_lt nz).mpr mLt)
    change (2*(2*M-2)+1)*(2^M.log2*(2*M-2)+1)≤v*w
    have shallow := mono (show 1≤a by omega)
    rw [pow_one] at shallow
    exact (Nat.mul_le_mul shallow (mono deep)).trans low
  | true =>
    have eq := equal rfl
    rw [←eq] at res
    have dvd := two_child_equal_chain_order oddMod res
    rw [repeated_source_binary_order D hs] at dvd
    have pLe : P≤a := Nat.le_of_dvd aPos dvd
    change (2^P*(2*M-2)+1)^2≤v*w
    rw [pow_two]
    exact (Nat.mul_le_mul (mono pLe) (mono (pLe.trans ordered))).trans low

noncomputable def canonicalTwoDelayedCharge (n : ℕ) (S : Finset ℕ)
    (s K t q : ℕ) (equalDepth : Bool) : ℕ := by
  classical
  exact if canonicalForkTwoDelayed n S t q (s^(K+1)) equalDepth then
    (2^((canonicalDoublingStop n S t q).2)*(2*twoDelayedForkFloor s K equalDepth-2)).log2
    else 0

theorem canonical_two_delayed_charge_le {n s j t q K : ℕ} {S : Finset ℕ}
    (D : Data n S) (mode : 13∣n ∨ S={11,17,19,53,79}) (hs : s∈S) (equalDepth : Bool)
    (hj : j∈plusIndices (n.factorization s)) (index : s∣j)
    (root : q∈oddBlockRoots s j) (above : t<q) (cut : 3≤t)
    (modDiv : s^(K+1)∣ordCompl[2] j) (exactTwo : canonicalStopExactTwo n S t q) :
    canonicalTwoDelayedCharge n S s K t q equalDepth≤(q-1).log2 := by
  classical
  unfold canonicalTwoDelayedCharge
  split_ifs with present
  · obtain ⟨p,e,layer,_,stop,_,_,prefixEq,oddIdx,_,_,_⟩ :=
      canonical_selected_shared_interruption D mode hs hj index root above
    obtain ⟨q2,qm⟩ := mem_erase.mp root
    have qp := Nat.prime_of_mem_primeFactors qm
    have qOrd := (repeated_block_root_profile D mode hs hj qp q2 (Nat.dvd_of_mem_primeFactors qm)).1
    have chosen := canonicalDoublingStop_eq qOrd above layer stop
    obtain ⟨v,w,r,z,a,b,distinct,children,pathA,pathB,aPos,ordered,equal,paidR,paidZ⟩ := present
    rw [chosen] at children
    change highOrdinaryChildren n S t p={v,w} at children
    unfold canonicalStopExactTwo at exactTwo
    rw [chosen] at exactTwo
    change p+1=2*(∏ x∈highOrdinaryChildren n S t p,x) at exactTwo
    rw [children,prod_insert (by simpa using distinct),prod_singleton] at exactTwo
    have child (x : ℕ) (hx : x∈({v,w}:Finset ℕ)) : x∈ordinary n S ∧ t<x := by
      rw [←children] at hx
      exact mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨vOrd,vHigh⟩ := child v (mem_insert_self _ _)
    obtain ⟨wOrd,wHigh⟩ := child w (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨rOrd,rHigh,first⟩ := multiplier_two_layer_exact vOrd vHigh pathA
    obtain ⟨zOrd,zHigh,second⟩ := multiplier_two_layer_exact wOrd wHigh pathB
    have odd (x : ℕ) (hx : x∈ordinary n S) : Odd x := by
      obtain ⟨prime,neTwo,_⟩ := mem_filter.mp hx
      exact (Nat.prime_of_mem_primeFactors prime).odd_of_ne_two neTwo
    have modOdd : Odd (s^(K+1)) := (((D.repeated s).mp hs).1.odd_of_ne_two
      ((D.repeated s).mp hs).2.1).pow
    have product := exact_two_product_positive modOdd (modDiv.trans oddIdx) exactTwo
    have low := two_delayed_certified_floor D hs equalDepth equal (odd r rOrd) (odd z zOrd)
      (by omega) (by omega) (by omega) (by omega) aPos ordered first second product paidR paidZ
    have twice := Nat.mul_le_mul_left 2 low
    have stopFloor : 2*twoDelayedForkFloor s K equalDepth-2≤p-1 := by omega
    have qFloor := Nat.mul_le_mul_left (2^e) stopFloor
    rw [←prefixEq] at qFloor
    rw [chosen]
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) qFloor)
  · exact Nat.zero_le _

/-- Preserve the previous charges and both two-delayed floors in one sum. -/
theorem five_index_exact_fork_two_delayed_packing {n s t J K : ℕ} {S : Finset ℕ}
    (D : Data n S) (mode : 13∣n ∨ S={11,17,19,53,79}) (hs : s∈S)
    (Kle : K≤(n.factorization s).factorization s) (cut : 3≤t) :
    let M := s^(K+1)
    let active := fun q => (shallowHighPayers n S t
      ((properRootPayers n S t q).filter (fun p => 1≤(p+1).factorization s))).Nonempty
    let e := n.factorization s
    let a := ordCompl[5] e
    let c := truncatedSourceExponent s K e
    (∑ j∈selectedFiveIndices n s J K,
      ∑ q∈@Finset.filter ℕ (fun q => active q ∧ canonicalStopExactTwo n S t q)
        (fun _ => Classical.propDecidable _) (highPrimitiveRoots s j t),
        max (max (canonicalExactForkFullIndexHeight n S t q j M) (canonicalPairedChainCharge n S s K t q))
        (max (canonicalTwoDelayedCharge n S s K t q false) (canonicalTwoDelayedCharge n S s K t q true)))≤
      (((s^e+1)*(s^(ordCompl[5] c)+1))/((s^a+1)*(s^c+1))).log2 := by
  classical
  intro M active e a c
  let I := selectedFiveIndices n s J K
  let Q := fun j => highPrimitiveRoots s j t
  let R := fun j => (Q j).filter (fun q => active q ∧ canonicalStopExactTwo n S t q)
  obtain ⟨sp,s2,_⟩ := (D.repeated s).mp hs
  have modOdd : Odd M := (sp.odd_of_ne_two s2).pow
  have each (j : ℕ) (hj : j∈I) (q : ℕ) (hq : q∈R j) :
      max (max (canonicalExactForkFullIndexHeight n S t q j M) (canonicalPairedChainCharge n S s K t q))
        (max (canonicalTwoDelayedCharge n S s K t q false) (canonicalTwoDelayedCharge n S s K t q true))≤(q-1).log2 := by
    obtain ⟨jPlus,sd,_,deep,_⟩ := mem_filter.mp hj
    obtain ⟨rootMem,payers,exactTwo⟩ := mem_filter.mp hq
    obtain ⟨root,above⟩ := mem_filter.mp rootMem
    have jPos := (Nat.pos_of_mem_divisors (mem_sdiff.mp jPlus).1).ne'
    have modDiv : M∣ordCompl[2] j :=
      Nat.dvd_ordCompl_of_dvd_not_dvd
        ((sp.pow_dvd_iff_le_factorization jPos).mpr (Nat.succ_le_of_lt deep))
        (fun h => (Nat.not_even_iff_odd.mpr modOdd) (even_iff_two_dvd.mpr h))
    apply max_le
    · apply max_le
      · apply max_le
        · change canonicalExactForkModulusHeight n S t q M≤(q-1).log2
          obtain ⟨signed,unsigned⟩ :=
            canonical_exact_fork_inherited_height D mode hs jPlus sd root above modOdd modDiv exactTwo payers
          let F := highOrdinaryChildren n S t (canonicalDoublingStop n S t q).1
          let U := F.filter (fun v : ℕ => (v:ZMod M)≠1 ∧ (v:ZMod M)≠-1)
          let B := max (t+1) (2*M-1)
          let C := max ((t+1)^2) (2*M-1)
          change (if U=∅ then (2*B^2-2).log2 else
            if (F \ U).Nonempty then (2*(B*C)-2).log2 else (2*C-2).log2)≤(q-1).log2
          by_cases empty : U=∅
          · rw [if_pos empty]
            exact signed empty
          · rw [if_neg empty]
            obtain ⟨_,plain,mixed⟩ := unsigned (nonempty_iff_ne_empty.mpr empty)
            by_cases hasSigned : (F \ U).Nonempty
            · rw [if_pos hasSigned]
              exact mixed hasSigned
            · rw [if_neg hasSigned]
              exact plain
        · have le := canonical_exact_fork_full_index_bound D mode hs jPlus sd root above cut exactTwo payers
          simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) le)
      · exact canonical_paired_chain_charge_le D mode hs jPlus sd root above cut modDiv exactTwo
    · exact max_le
        (canonical_two_delayed_charge_le D mode hs false jPlus sd root above cut modDiv exactTwo)
        (canonical_two_delayed_charge_le D mode hs true jPlus sd root above cut modDiv exactTwo)
  have packed : (∑ j∈I,∑ q∈R j,max (max (canonicalExactForkFullIndexHeight n S t q j M) (canonicalPairedChainCharge n S s K t q))
        (max (canonicalTwoDelayedCharge n S s K t q false) (canonicalTwoDelayedCharge n S s K t q true)))≤
      fiveIndexRootLogHeight n s t J K := by
    change _≤∑ j∈I,∑ q∈Q j,(q-1).log2
    apply sum_le_sum
    intro j hj
    exact (sum_le_sum (each j hj)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have filterEq (j : ℕ) : @Finset.filter ℕ (fun q => active q ∧ canonicalStopExactTwo n S t q)
      (fun _ => Classical.propDecidable _) (highPrimitiveRoots s j t)=R j := by
    ext q
    simp only [R,Q,mem_filter]
  rw [sum_congr rfl (fun j _ => sum_congr (filterEq j) (fun _ _ => rfl))]
  exact packed.trans (five_index_root_height_combined_log D hs Kle)

/-- Count only the part of the two-delayed floor that is not already
covered by the prior height charge at that root. -/
theorem five_index_two_delayed_height_excess {n s t J K : ℕ} {S : Finset ℕ}
    (D : Data n S) (mode : 13∣n ∨ S={11,17,19,53,79}) (hs : s∈S)
    (Kle : K≤(n.factorization s).factorization s) (cut : 3≤t) :
    let M := s^(K+1)
    let active := fun q => (shallowHighPayers n S t
      ((properRootPayers n S t q).filter (fun p => 1≤(p+1).factorization s))).Nonempty
    let I := selectedFiveIndices n s J K
    let R := fun j => @Finset.filter ℕ (fun q => active q ∧ canonicalStopExactTwo n S t q)
      (fun _ => Classical.propDecidable _) (highPrimitiveRoots s j t)
    let prior := fun j q => max (canonicalExactForkFullIndexHeight n S t q j M)
      (canonicalPairedChainCharge n S s K t q)
    let delayed := fun q => max (canonicalTwoDelayedCharge n S s K t q false)
      (canonicalTwoDelayedCharge n S s K t q true)
    let e := n.factorization s
    let a := ordCompl[5] e
    let c := truncatedSourceExponent s K e
    let cap := (((s^e+1)*(s^(ordCompl[5] c)+1))/((s^a+1)*(s^c+1))).log2
    (∑ j∈I,∑ q∈R j,(delayed q-prior j q))≤cap-(∑ j∈I,∑ q∈R j,prior j q) := by
  classical
  intro M active I R prior delayed e a c cap
  have pack : (∑ j∈I,∑ q∈R j,max (prior j q) (delayed q))≤cap :=
    five_index_exact_fork_two_delayed_packing D mode hs Kle cut
  have split : (∑ j∈I,∑ q∈R j,max (prior j q) (delayed q)) =
      (∑ j∈I,∑ q∈R j,prior j q)+(∑ j∈I,∑ q∈R j,(delayed q-prior j q)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro q _
    exact (Nat.add_sub_of_le (le_max_left _ _)).symm.trans
      (congrArg (fun a : ℕ => prior j q+a) (by omega))
  rw [split] at pack
  omega

#print axioms two_delayed_certified_floor
#print axioms canonical_two_delayed_charge_le
#print axioms five_index_exact_fork_two_delayed_packing
#print axioms five_index_two_delayed_height_excess

end FiveSeedForest
