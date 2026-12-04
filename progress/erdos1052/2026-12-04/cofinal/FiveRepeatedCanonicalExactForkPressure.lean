import FiveRepeatedCanonicalExactForkModulus

namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog Finset

/-- The common height floor for every active exact-two stop. -/
def canonicalExactForkBaseHeight (t M : ℕ) : ℕ :=
  (2*max ((t+1)^2) (2*M-1)-2).log2

/-- Retain the height above the common floor at signed and mixed forks. -/
noncomputable def fiveIndexExactForkHeightPremium
    (n : ℕ) (S : Finset ℕ) (s t J K : ℕ) : ℕ := by
  classical
  let M := s^(K+1)
  exact ∑ j∈selectedFiveIndices n s J K,
    ∑ q∈(highPrimitiveRoots s j t).filter (fun q =>
      ((properRootPayers n S t q).filter (fun p => 1≤(p+1).factorization s)).Nonempty ∧
        canonicalStopExactTwo n S t q),
      (canonicalExactForkModulusHeight n S t q M-canonicalExactForkBaseHeight t M)

theorem canonical_exact_fork_base_le_height {n t q M : ℕ} {S : Finset ℕ} :
    canonicalExactForkBaseHeight t M≤canonicalExactForkModulusHeight n S t q M := by
  classical
  let F := highOrdinaryChildren n S t (canonicalDoublingStop n S t q).1
  let U := F.filter (fun p : ℕ => (p:ZMod M)≠1 ∧ (p:ZMod M)≠-1)
  let B := max (t+1) (2*M-1)
  let C := max ((t+1)^2) (2*M-1)
  have one : 1≤B := (show 1≤t+1 from Nat.succ_pos t).trans (le_max_left _ _)
  have logLe {a b : ℕ} (le : a≤b) : (2*a-2).log2≤(2*b-2).log2 := by
    have twice := Nat.mul_le_mul_left 2 le
    simpa only [Nat.log2_eq_log_two] using
      (Nat.log_mono_right (b:=2) (show 2*a-2≤2*b-2 by omega))
  change (2*C-2).log2≤(if U=∅ then (2*B^2-2).log2 else
    if (F \ U).Nonempty then (2*(B*C)-2).log2 else (2*C-2).log2)
  by_cases empty : U=∅
  · rw [if_pos empty]
    apply logLe
    apply max_le
    · exact Nat.pow_le_pow_left (le_max_left _ _) _
    · exact (le_max_right _ _).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega))
  · rw [if_neg empty]
    by_cases signed : (F \ U).Nonempty
    · rw [if_pos signed]
      exact logLe (Nat.le_mul_of_pos_left _ (by omega))
    · rw [if_neg signed]

private theorem canonical_exact_family_nonempty_iff {n s t q : ℕ} {S : Finset ℕ}
    (qOrd : q∈ordinary n S) :
    let F := (properRootPayers n S t q).filter (fun p => 1≤(p+1).factorization s)
    (shallowHighPayers n S t F).Nonempty ↔ F.Nonempty := by
  classical
  intro F
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,shallowHighPayers_subset hp⟩
  · rintro ⟨p,hp⟩
    have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp qOrd).1
    have high (v : ℕ) (hv : v∈F) : v∈ordinary n S ∧ t<v := by
      have tree : v∈highOrdinarySubtree n S t q := by
        rw [high_subtree_eq_root_forest qOrd qp]
        exact (mem_erase.mp (mem_filter.mp hv).1).2
      exact mem_filter.mp (mem_filter.mp tree).1
    have covered : p∈(shallowHighPayers n S t F).biUnion (highOrdinarySubtree n S t) := by
      rw [shallowHighPayers_cover high]
      exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_filter.mpr (high p hp),.refl⟩⟩
    obtain ⟨v,hv,_⟩ := mem_biUnion.mp covered
    exact ⟨v,hv⟩

set_option maxHeartbeats 800000 in
/-- Packing retains both the common exact-stop floor and the excess
height from the signed and mixed forks. -/
theorem five_index_exact_fork_base_and_premium {n s t J K : ℕ} {S : Finset ℕ}
    (D : Data n S) (mode : 13∣n ∨ S={11,17,19,53,79}) (hs : s∈S)
    (Kle : K≤(n.factorization s).factorization s) :
    let e := n.factorization s
    let a := ordCompl[5] e
    let c := truncatedSourceExponent s K e
    canonicalExactForkBaseHeight t (s^(K+1))*fiveIndexActiveExactStopCount n S s t J K+
      fiveIndexExactForkHeightPremium n S s t J K≤
      (((s^e+1)*(s^(ordCompl[5] c)+1))/((s^a+1)*(s^c+1))).log2 := by
  classical
  intro e a c
  let I := selectedFiveIndices n s J K
  let Q := fun j => highPrimitiveRoots s j t
  let F := fun q => (properRootPayers n S t q).filter (fun p => 1≤(p+1).factorization s)
  let R := fun j => (Q j).filter (fun q => (F q).Nonempty ∧ canonicalStopExactTwo n S t q)
  let E := fun j => @Finset.filter ℕ
    (fun q => (shallowHighPayers n S t (F q)).Nonempty ∧ canonicalStopExactTwo n S t q)
    (fun _ => Classical.propDecidable _) (Q j)
  let M := s^(K+1)
  let v := canonicalExactForkBaseHeight t M
  let cost := fun q => canonicalExactForkModulusHeight n S t q M
  have same (j : ℕ) (hj : j∈I) : E j=R j := by
    ext q
    simp only [E,R,mem_filter]
    by_cases rootMem : q∈Q j
    · obtain ⟨jPlus,_,_,_,_⟩ := mem_filter.mp hj
      obtain ⟨root,_⟩ := mem_filter.mp rootMem
      obtain ⟨q2,qm⟩ := mem_erase.mp root
      have qp := Nat.prime_of_mem_primeFactors qm
      have qOrd := (repeated_block_root_profile D mode hs jPlus qp q2 (Nat.dvd_of_mem_primeFactors qm)).1
      have eq : (shallowHighPayers n S t (F q)).Nonempty ↔ (F q).Nonempty :=
        canonical_exact_family_nonempty_iff qOrd
      simp only [rootMem,true_and,eq]
    · simp only [rootMem,false_and]
  have block (j : ℕ) : v*(R j).card+(∑ q∈R j,(cost q-v))=∑ q∈R j,cost q := by
    have ones : v*(R j).card=∑ _∈R j,v := by simp [Nat.mul_comm]
    rw [ones,←sum_add_distrib]
    apply sum_congr rfl
    intro q _
    exact Nat.add_sub_of_le (canonical_exact_fork_base_le_height (n:=n) (S:=S) (q:=q))
  have height : (∑ j∈I,∑ q∈E j,cost q)≤_ :=
    five_index_exact_fork_inherited_height_packing D mode hs Kle
  have countEq : fiveIndexActiveExactStopCount n S s t J K=∑ j∈I,(R j).card := by
    unfold fiveIndexActiveExactStopCount
    apply sum_congr rfl
    intro j _
    congr 1
    ext q
    simp only [R,mem_filter]
    rfl
  rw [countEq]
  change v*(∑ j∈I,(R j).card)+(∑ j∈I,∑ q∈R j,(cost q-v))≤_
  rw [mul_sum,←sum_add_distrib]
  refine (sum_le_sum (s:=I) (fun j hj => ?_)).trans height
  rw [block,same j hj]

theorem five_index_all_active_stop_refined_pressure {n s t J K m : ℕ} {S : Finset ℕ}
    (D : Data n S) (mode : 13∣n ∨ S={11,17,19,53,79}) (hs : s∈S)
    (evenExp : 2∣n.factorization s) (deep : K+2≤(n.factorization s).factorization s)
    (fiveDeep : 4≤(n.factorization s).factorization 5) (mPos : 0<m) (cut : 2^m≤t+1) (tThree : 3≤t) :
    let A := descendantCutoffAllowance s t J+s^4+(sourceFactor n s).factorization 2+
      ∑ r∈S.erase s,(sourcePayment n S r s+sourcePayment n S r 2)
    let e := n.factorization s
    let a := ordCompl[5] e
    let b := truncatedSourceExponent s K e
    let c := ordCompl[5] b
    let h := (((s^e+1)*(s^c+1))/((s^a+1)*(s^b+1))).log2
    let u := min (e.factorization 2) (2*m)
    let v := canonicalExactForkBaseHeight t (s^(K+1))
    v*((m-1)*e+16*(m-1)*fiveIndexRootCount n s t J K+
      16*(m*s.log2-(m-1))*fiveIndexDescendantPayment n S s t J K s+
      16*u*fiveIndexActiveSourceCount n S s t J K)+
      16*u*fiveIndexExactForkHeightPremium n S s t J K≤
      v*(16*m*h+16*(m-1)*A)+16*u*h := by
  intro A e a b c h u v
  let L := fiveIndexActiveNonexactStopCount n S s t J K
  let E := fiveIndexActiveExactStopCount n S s t J K
  let P := fiveIndexExactForkHeightPremium n S s t J K
  let X := (m-1)*e+16*(m-1)*fiveIndexRootCount n s t J K+
    16*(m*s.log2-(m-1))*fiveIndexDescendantPayment n S s t J K s
  let cap := 16*m*h+16*(m-1)*A
  have counted : X+16*(u*L)≤cap :=
    five_index_canonical_counted_doubling_pressure D mode hs evenExp deep fiveDeep mPos cut tThree
  have packed : v*E+P≤h := five_index_exact_fork_base_and_premium D mode hs (by omega)
  rw [five_index_active_stop_count_partition]
  change v*(X+16*u*(L+E))+16*u*P≤v*cap+16*u*h
  calc
    _ = v*(X+16*(u*L))+16*u*(v*E+P) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left v counted) (Nat.mul_le_mul_left (16*u) packed)

/-- At an exact-two stop above three, the child product inherits
both the odd index modulus and the ordinary-prime residue modulo six. -/
theorem exact_two_child_product_lcm_bound {n t p M : ℕ} {S : Finset ℕ}
    (D : Data n S) (cut : 3≤t) (modOdd : Odd M) (index : M∣p-1)
    (active : (highOrdinaryChildren n S t p).Nonempty)
    (factor : p+1=2*(∏ v∈highOrdinaryChildren n S t p,v)) :
    Nat.lcm 6 M+1≤∏ v∈highOrdinaryChildren n S t p,v := by
  classical
  let F := highOrdinaryChildren n S t p
  let A := ∏ v∈F,v
  have high (v : ℕ) (hv : v∈F) : t<v := (mem_filter.mp (mem_filter.mp hv).1).2
  have ordinaryV (v : ℕ) (hv : v∈F) : v∈ordinary n S :=
    (mem_filter.mp (mem_filter.mp hv).1).1
  have oddV (v : ℕ) (hv : v∈F) : Odd v := by
    obtain ⟨vm,v2,_⟩ := mem_filter.mp (ordinaryV v hv)
    exact (Nat.prime_of_mem_primeFactors vm).odd_of_ne_two v2
  have product (G : Finset ℕ) (sub : G⊆F) : Odd (∏ v∈G,v) ∧ (∏ v∈G,v)%3=1 := by
    induction G using Finset.induction_on with
    | empty => simp
    | @insert v G hv ih =>
      have vF := sub (mem_insert_self _ _)
      obtain ⟨oddG,modG⟩ := ih (fun w hw => sub (mem_insert_of_mem hw))
      have modV := ordinary_mod_three D (ordinaryV v vF) (by have := high v vF; omega)
      rw [prod_insert hv]
      refine ⟨(oddV v vF).mul oddG,?_⟩
      rw [Nat.mul_mod,modV,modG]
  obtain ⟨oddA,modA⟩ := product F Subset.rfl
  obtain ⟨v,hv⟩ := active
  have vLe : v≤A := single_le_prod' (f:=id) (fun w hw => show 1≤w from
    Nat.succ_le_of_lt ((Nat.zero_le t).trans_lt (high w hw))) hv
  have aLarge : 1<A := by have := high v hv; omega
  have d2 : 2∣A-1 := by
    obtain ⟨a,eq⟩ := oddA
    exact ⟨a,by omega⟩
  have d3 : 3∣A-1 := by
    refine ⟨A/3,?_⟩
    have eq := Nat.mod_add_div A 3
    omega
  have d6 : 6∣A-1 := (by decide : (2:ℕ).Coprime 3).mul_dvd_of_dvd_of_dvd d2 d3
  have dM : M∣A-1 := exact_two_product_positive modOdd index factor
  have le := Nat.le_of_dvd (show 0<A-1 by omega) (Nat.lcm_dvd d6 dM)
  change Nat.lcm 6 M+1≤A
  omega

#print axioms exact_two_child_product_lcm_bound
#print axioms canonical_exact_fork_base_le_height
#print axioms five_index_exact_fork_base_and_premium
#print axioms five_index_all_active_stop_refined_pressure

end FiveSeedForest
