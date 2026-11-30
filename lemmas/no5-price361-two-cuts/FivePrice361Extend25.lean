import FivePrice361Extend25Cover
import FivePrice361Extend25Search

namespace Price361Extend25
open FiveSeedForest FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 5600000
set_option maxRecDepth 14000

theorem interval_valid {E : Finset ℕ}
    (positive : ∀r∈initial∪E,0<r)
    (hi : abundance (initial∪E)≤(1083:ℚ)/1024)
    (lo : 1-abundance (initial∪E)/((1083:ℚ)/1024*(4294967295/4294967296)) ≤
        16/(21*(2:ℚ)^25)+2*((smallHeads (initial∪E)).card+1:ℚ)/((2:ℚ)^25-1)) :
    inInterval E := by
  classical
  let U:=initial∪E
  let u:=∏r∈U,(r+1)
  let v:=∏r∈U,r
  let D:=cutDenominator
  let M:=cutLoss U
  let H:ℚ:=(smallHeads U).card
  have pp : 0<v := prod_pos positive
  have vp : (0:ℚ)<v := by exact_mod_cast pp
  have dm : (0:ℚ)<D := by norm_num [D,cutDenominator]
  have lp : (0:ℚ)<(1083:ℚ)/1024*(4294967295/4294967296) := by norm_num
  have A : abundance U*(v:ℚ)=u := by
    have fact := list_abundance U.toList (nodup_toList U) (fun r rm => positive r (mem_toList.mp rm))
    simpa only [u,v,toList_toFinset,prod_toList,prod_map_toList] using fact
  have upper := mul_le_mul_of_nonneg_right hi vp.le
  change abundance U*v ≤ 1083/1024*(v:ℚ) at upper
  rw [A] at upper
  have ub : (u:ℚ)*1024≤(v:ℚ)*1083 := by linarith only [upper]
  refine ⟨by exact_mod_cast ub,?_⟩
  change (D-M)*v*1083*4294967295≤u*1024*4294967296*D
  by_cases h : M≤D
  · have f : (M:ℚ)/D=16/(21*(2:ℚ)^25)+2*(H+1)/((2:ℚ)^25-1) := by
      dsimp [M,D,H,cutLoss,cutDenominator]
      push_cast
      norm_num
      ring
    rw [←f] at lo
    have f' : (1-(M:ℚ)/D)*((1083:ℚ)/1024*(4294967295/4294967296))≤abundance U :=
      (le_div_iff₀ lp).mp (by linarith only [lo])
    have lower := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f' vp.le) dm.le
    rw [A] at lower
    have k : ((D:ℚ)-M)*v*1083*4294967295 ≤ (u:ℚ)*1024*4294967296*D := by
      field_simp [dm.ne'] at lower
      nlinarith only [lower]
    rw [←Nat.cast_sub h] at k
    exact_mod_cast k
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]
    simp only [zero_mul,Nat.zero_le]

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

private theorem known_child {n d q r : ℕ} {S : Finset ℕ} (D : Data n S)
    (qm : q.Prime) (q2 : q≠2) (away : q∉S) (edge : q∣r+1)
    (rm : r∈blockForest n S d) : q∈blockForest n S d := by
  classical
  have ro : r∈ordinary n S := (mem_filter.mp rm).1
  have shifted : r+1∣2*n := by
    have dv := shift D (mem_filter.mp ro).1
    change sourceFactor n r∣2*n at dv
    rwa [ordinary_factor D ro] at dv
  have om : q∈ordinary n S := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨qm,to_n qm q2 (edge.trans shifted),D.perfect.2.ne'⟩,q2,away⟩
  exact child_in_forest rm (mem_filter.mpr ⟨om,edge⟩)

theorem excludes_37087_and_131071 {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (lower : 32≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361) :
    (blockForest n S d).filter (·<131072)≠initial := by
  classical
  intro initialCut
  let T := blockForest n S d
  let U := T.filter (·<33554432)
  let R := T\U
  let E := U\initial
  have ic : initial=T.filter (·<131072) := initialCut.symm
  have sub : U⊆T := filter_subset _ _
  have baseSub : initial⊆U := by
    rw [ic]
    intro q qm
    obtain ⟨qt,lo⟩ := mem_filter.mp qm
    exact mem_filter.mpr ⟨qt,lo.trans (by decide : 131072<33554432)⟩
  have union : initial∪E=U := by
    ext q
    by_cases b : q∈initial
    · simp [E,b,baseSub b]
    · simp [E,b]
  have eSub : E⊆entries := by
    intro r rm
    obtain ⟨ru,ri⟩ := mem_sdiff.mp rm
    exact (mem_union.mp (cover D price initialCut ru)).resolve_left ri
  have bigOrdinary {q : ℕ} (lo : 79<q) : q∉S := by
    rcases D.shape with eq|eq <;>
      simp only [eq,mem_insert,mem_singleton] <;> omega
  have inT {r : ℕ} (rE : r∈E) : r∈T := sub (mem_sdiff.mp rE).1
  have prereq (rm : 2096893∈E) : 1048447∈E := by
    have ct := known_child D (q:=1048447) (by norm_num) (by decide)
      (bigOrdinary (by decide)) (by decide) (inT rm)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ct,by decide⟩,by decide +kernel⟩
  have unique {q r s : ℕ} (qT : q∈T) (rE : r∈E) (sE : s∈E)
      (rd : q∣r+1) (sd : q∣s+1) : r=s :=
    unique_supplier D qT (inT rE) (inT sE) rd sd
  have u1 : ¬(262111∈E ∧ 1048447∈E) := by
    rintro ⟨ar,br⟩
    have eq := unique (q:=8191) (sub (baseSub (by decide +kernel))) ar br (by decide) (by decide)
    omega
  have u2 : ¬(262111∈E ∧ 4980127∈E) := by
    rintro ⟨ar,br⟩
    have eq := unique (q:=8191) (sub (baseSub (by decide +kernel))) ar br (by decide) (by decide)
    omega
  have u3 : ¬(524221∈E ∧ 9960217∈E) := by
    rintro ⟨ar,br⟩
    have ct := known_child D (q:=262111) (by norm_num) (by decide)
      (bigOrdinary (by decide)) (by decide) (inT ar)
    have eq := unique ct ar br (by decide) (by decide)
    omega
  have u4 : ¬(1048573∈E ∧ 16777183∈E) := by
    rintro ⟨ar,br⟩
    have ct := known_child D (q:=524287) (by norm_num) (by decide)
      (bigOrdinary (by decide)) (by decide) (inT ar)
    have eq := unique ct ar br (by decide) (by decide)
    omega
  have pay := selected_gcd_product D (F:=block d) sub
  change (∏r∈U,Nat.gcd (oddPrice S T) (r+1))=oddPrice S U at pay
  have pay0 : (∏r∈initial,Nat.gcd 361 (r+1))=19 := by decide +kernel
  have hprice : oddPrice S T=361 := price
  rw [hprice] at pay
  have both : (∏r∈E,Nat.gcd 361 (r+1))*19=oddPrice S U := by
    rw [←pay,←pay0]
    exact prod_sdiff baseSub
  have floorPay : 19≤oddPrice S U := by
    rw [←both]
    have p : 0<∏r∈E,Nat.gcd 361 (r+1) := prod_pos (fun r _ => Nat.gcd_pos_of_pos_left _ (by decide))
    omega
  have budget := two_cost_remaining D sub cheap
  have oneLeft : oddCost S R≤1 := by
    change oddCost S R≤remainingTwo (oddPrice S U) at budget
    by_cases big : 79<oddPrice S U
    · simp [remainingTwo,big] at budget
      omega
    · simpa [remainingTwo,big,show 1<oddPrice S U by omega] using budget
  have raw := small_forest_tail (F:=block d) (b:=25) D (by decide) (by decide)
  change 1-1/abundance R≤16/(21*(2:ℚ)^25)+
    2*((smallHeads U).card+oddCost S R:ℚ)/((2:ℚ)^25-1) at raw
  have tail : 1-1/abundance R≤16/(21*(2:ℚ)^25)+
       2*((smallHeads U).card+1:ℚ)/((2:ℚ)^25-1) := raw.trans (by gcongr; exact_mod_cast oneLeft)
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
  have positive : ∀r∈initial∪E,0<r := by
    rw [union]
    intro r rm
    have ro : r∈ordinary n S := (mem_filter.mp (sub rm)).1
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp ro).1).pos
  exact no_extended_cut E (mem_powerset.mpr eSub) ⟨prereq,u1,u2,u3,u4⟩ (interval_valid positive hiU loU)


def remainingCuts : List (List ℕ) :=
  Price361Extend23.remainingCuts.filter (fun t => t != [31,61,127,8191,37087,131071])

theorem remaining_cut_count : remainingCuts.length=2 := by decide +kernel

theorem two_cut_classification {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pr : d.Prime) (other : d≠7) (lower : 32≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361)
    (has31 : 31∈blockForest n S d) :
    ∃cut∈remainingCuts,cut.toFinset=(blockForest n S d).filter (·<131072) := by
  obtain ⟨t,tm,eq⟩ := Price361Extend23.three_cut_classification D big h13 ids pr other lower cheap price has31
  refine ⟨t,List.mem_filter.mpr ⟨tm,?_⟩,eq⟩
  suffices ne : t≠[31,61,127,8191,37087,131071] by simpa
  intro clash
  subst t
  exact excludes_37087_and_131071 D ids pr lower cheap price eq.symm

end Price361Extend25

#print axioms Price361Extend25.excludes_37087_and_131071
#print axioms Price361Extend25.two_cut_classification
#print axioms Price361Extend25.remaining_cut_count
