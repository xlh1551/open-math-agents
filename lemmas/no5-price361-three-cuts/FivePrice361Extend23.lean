import FivePrice361Extend23Cover
import FivePrice361Extend23Search

namespace Price361Extend23
open FiveSeedForest FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 5600000
set_option maxRecDepth 14000

private theorem unique_supplier {n d q r s : ℕ} {S : Finset ℕ} (D : Data n S)
    (qm : q∈blockForest n S d) (rm : r∈blockForest n S d) (sm : s∈blockForest n S d)
    (rd : q∣r+1) (sd : q∣s+1) : r=s := by
  classical
  by_contra ne
  have om {z : ℕ} (m : z∈blockForest n S d) : z∈ordinary n S := (mem_filter.mp m).1
  obtain ⟨qn,q2,qs⟩:=mem_filter.mp (om qm)
  exact separated D (mem_filter.mp (om rm)).1 (mem_filter.mp (om sm)).1 ne
    (Nat.prime_of_mem_primeFactors qn) q2 qs
    (show q∣sourceFactor n r by rwa [ordinary_factor D (om rm)])
    (show q∣sourceFactor n s by rwa [ordinary_factor D (om sm)])

private theorem child_of_2096893 {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (rm : 2096893∈blockForest n S d) : 1048447∈blockForest n S d := by
  classical
  have ro : 2096893∈ordinary n S := (mem_filter.mp rm).1
  have pr : Nat.Prime 1048447 := by norm_num
  have odd : (1048447:ℕ)≠2 := by decide
  have edge : (1048447:ℕ)∣2096893+1 := by decide
  have shiftD : 2096893+1∣2*n := by
    have dv := shift D (mem_filter.mp ro).1
    change sourceFactor n 2096893∣2*n at dv
    rwa [ordinary_factor D ro] at dv
  have away : 1048447∉S := by
    rcases D.shape with eq|eq <;> rw [eq] <;> decide
  have om : 1048447∈ordinary n S := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨pr,to_n pr odd (edge.trans shiftD),D.perfect.2.ne'⟩,odd,away⟩
  exact child_in_forest rm (mem_filter.mpr ⟨om,edge⟩)

theorem excludes_44041_and_131071 {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (lower : 32≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361) :
    (blockForest n S d).filter (·<131072)≠initial := by
  classical
  intro initialCut
  let T := blockForest n S d
  let U := T.filter (·<8388608)
  let R := T\U
  let E := U\initial
  have ic : initial=T.filter (·<131072) := initialCut.symm
  have sub : U⊆T := filter_subset _ _
  have baseSub : initial⊆U := by
    rw [ic]
    intro q qm
    obtain ⟨qt,lo⟩ := mem_filter.mp qm
    exact mem_filter.mpr ⟨qt,lo.trans (by decide : 131072<8388608)⟩
  have union : initial∪E=U := by
    ext q
    by_cases b : q∈initial
    · simp [E,b,baseSub b]
    · simp [E,b]
  have eSub : E⊆entries := by
    intro r rm
    obtain ⟨ru,ri⟩ := mem_sdiff.mp rm
    exact (mem_union.mp (cover D price initialCut ru)).resolve_left ri
  have prereq (rm : 2096893∈E) : 1048447∈E := by
    have rt := sub (mem_sdiff.mp rm).1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨child_of_2096893 D rt,by decide⟩,by decide +kernel⟩
  have u1 : ¬(262111∈E ∧ 1048447∈E) := by
    rintro ⟨ar,br⟩
    have eq := unique_supplier D (q:=8191) (sub (baseSub (by decide +kernel)))
      (sub (mem_sdiff.mp ar).1) (sub (mem_sdiff.mp br).1) (by decide) (by decide)
    omega
  have u2 : ¬(352327∈E ∧ 1409311∈E) := by
    rintro ⟨ar,br⟩
    have eq := unique_supplier D (q:=44041) (sub (baseSub (by decide +kernel)))
      (sub (mem_sdiff.mp ar).1) (sub (mem_sdiff.mp br).1) (by decide) (by decide)
    omega
  have pay := selected_gcd_product D (F:=block d) sub
  change (∏r∈U,Nat.gcd (oddPrice S T) (r+1))=oddPrice S U at pay
  have pay0 : (∏r∈initial,Nat.gcd 361 (r+1))=361 := by decide +kernel
  have hprice : oddPrice S T=361 := price
  rw [hprice] at pay
  have both : (∏r∈E,Nat.gcd 361 (r+1))*361=oddPrice S U := by
    rw [←pay,←pay0]
    exact prod_sdiff baseSub
  have floorPay : 361≤oddPrice S U := by
    rw [←both]
    have p : 0<∏r∈E,Nat.gcd 361 (r+1) := prod_pos (fun r _ => Nat.gcd_pos_of_pos_left _ (by decide))
    omega
  have budget := two_cost_remaining D sub cheap
  have free : oddCost S R=0 := by
    change oddCost S R≤remainingTwo (oddPrice S U) at budget
    simp [remainingTwo,show 79<oddPrice S U by omega] at budget
    exact budget
  have tail := small_forest_tail (F:=block d) (b:=23) D (by decide) (by decide)
  change 1-1/abundance R≤16/(21*(2:ℚ)^23)+
    2*((smallHeads U).card+oddCost S R:ℚ)/((2:ℚ)^23-1) at tail
  rw [free] at tail
  simp only [Nat.cast_zero,add_zero] at tail
  have lo := prime_price361_abundance_lower_32 D ids pr lower price
  have hi := (prime_price361_abundance_cap D ids pr (by omega : d≠2) price).le
  let L : ℚ := (1083:ℚ)/1024*(4294967295/4294967296)
  have posL : 0<L := by norm_num [L]
  have posR : 0<abundance R := prod_pos (fun _ _ => by positivity)
  have split : abundance R*abundance U=abundance T := prod_sdiff sub
  have ratio : 1/abundance R≤abundance U/L := by
    apply (div_le_div_iff₀ posR posL).mpr
    rwa [mul_comm (abundance U),split,one_mul]
  have loU := (sub_le_sub_left ratio 1).trans tail
  have mono : abundance U≤abundance T := by
    apply prod_le_prod_of_subset_of_one_le sub
    · intro p _
      positivity
    · intro p _ _
      exact le_add_of_nonneg_right (by positivity)
  have hiU := mono.trans hi
  rw [←union] at loU hiU
  exact no_extended_cut E (mem_powerset.mpr eSub) prereq u1 u2 hiU loU


def remainingCuts : List (List ℕ) :=
  price361FinalCuts.filter (fun t => t != [31,61,127,8191,44041,131071])

theorem remaining_cut_count : remainingCuts.length=3 := by decide +kernel

theorem three_cut_classification {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pr : d.Prime) (other : d≠7) (lower : 32≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361)
    (has31 : 31∈blockForest n S d) :
    ∃cut∈remainingCuts,cut.toFinset=(blockForest n S d).filter (·<131072) := by
  obtain ⟨t,tm,eq⟩ := price361_four_cut_classification D big h13 ids pr other lower cheap price has31
  refine ⟨t,List.mem_filter.mpr ⟨tm,?_⟩,eq⟩
  suffices ne : t≠[31,61,127,8191,44041,131071] by simpa
  intro clash
  subst t
  exact excludes_44041_and_131071 D ids pr lower cheap price eq.symm

end Price361Extend23

#print axioms Price361Extend23.excludes_44041_and_131071
#print axioms Price361Extend23.three_cut_classification
#print axioms Price361Extend23.remaining_cut_count
