import FivePrice361CutWalkSound
import FivePrice361CutCoverage
import FivePrice361Requires127
import FivePrice361CommonSupplierCut

namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
open Price361Cut (pool paid links)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

private theorem list_subset_positive {n d : ℕ} {S : Finset ℕ} {t : List ℕ}
    (sub : t.toFinset⊆blockForest n S d) : ∀r∈t,0<r := by
  classical
  intro r rm
  have rt:=sub (List.mem_toFinset.mpr rm)
  have ro : r∈ordinary n S := (mem_filter.mp rt).1
  exact (Nat.prime_of_mem_primeFactors (mem_filter.mp ro).1).pos

private theorem no_overfull_prefix {n d : ℕ} {S : Finset ℕ}
    (cap : abundance (blockForest n S d)≤(1083:ℚ)/1024)
    (t : List ℕ) (nd : t.Nodup) (sub : t.toFinset⊆blockForest n S d) :
    Price361Cut.above t=false := by
  have low : abundance t.toFinset≤abundance (blockForest n S d) := by
    apply prod_le_prod_of_subset_of_one_le sub
    · intro r _
      positivity
    · intro r _ _
      exact le_add_of_nonneg_right (by positivity)
  have h := mul_le_mul_of_nonneg_right (low.trans cap) (show (0:ℚ)≤t.prod by positivity)
  rw [list_abundance t nd (list_subset_positive sub)] at h
  have a : ((t.map (fun z : ℕ => z+1)).prod:ℚ)*1024*262143≤(t.prod:ℚ)*1083*262144 := by
    linarith only [h,show (0:ℚ)≤t.prod by positivity]
  have z : (t.map (·+1)).prod*1024*262143≤t.prod*1083*262144 := by exact_mod_cast a
  exact decide_eq_false (not_lt_of_ge z)

private theorem price361_cut_tail {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361)
    (t : List ℕ) (nd : t.Nodup) (eq : t.toFinset=(blockForest n S d).filter (·<131072)) :
    1-1/abundance (blockForest n S d\t.toFinset) ≤
      (Price361Cut.loss t:ℚ)/Price361Cut.D := by
  let T := blockForest n S d
  let R := T\t.toFinset
  have sub : t.toFinset⊆T := eq ▸ filter_subset _ _
  have pay := list_gcd_product D t nd sub
  change (t.map (fun r => Nat.gcd (oddPrice S (blockForest n S d)) (r+1))).prod=oddPrice S t.toFinset at pay
  rw [price] at pay
  have paidEq : paid t=oddPrice S t.toFinset := pay
  have room := two_cost_remaining D sub cheap
  rw [←paidEq] at room
  let H := (SingleVertexTable.forestHeads t).length
  let C := remainingTwo (paid t)
  have room' : (oddCost S R:ℚ)≤C := by exact_mod_cast room
  have raw:=small_forest_tail (F:=block d) (b:=17) D (by decide) (by decide)
  change 1-1/abundance (T\T.filter (·<131072))≤
    16/(21*(2:ℚ)^17)+2*((smallHeads (T.filter (·<131072))).card+
      oddCost S (T\T.filter (·<131072)):ℚ)/((2:ℚ)^17-1) at raw
  change t.toFinset=T.filter (·<131072) at eq
  rw [←eq,head_count t nd] at raw
  change 1-1/abundance R≤_ at raw
  change 1-1/abundance R≤_
  calc
    _ ≤ 16/(21*(2:ℚ)^17)+2*((H:ℚ)+oddCost S R)/((2:ℚ)^17-1) := raw
    _ ≤ 16/(21*(2:ℚ)^17)+2*((H:ℚ)+C)/((2:ℚ)^17-1) := by gcongr
    _ = (Price361Cut.loss t:ℚ)/Price361Cut.D := by
      change _ = ((16*(131072-1)+42*131072*(H+C):ℕ):ℚ)/(21*131072*(131072-1):ℕ)
      push_cast
      norm_num
      ring

private theorem price361_cut_not_excess {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (p2 : d≠2) (lower : 32≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361)
    (t : List ℕ) (nd : t.Nodup) (eq : t.toFinset=(blockForest n S d).filter (·<131072)) :
    Price361Cut.excess t=false := by
  classical
  let T:=blockForest n S d
  let R:=T\t.toFinset
  have sub : t.toFinset⊆T := eq ▸ filter_subset _ _
  have level : 1≤abundance R := one_le_prod (fun r _ => le_add_of_nonneg_right (by positivity))
  have mass : abundance T*(t.prod:ℚ)=abundance R*((t.map (·+1)).prod:ℕ) := by
    have split : abundance R*abundance t.toFinset=abundance T := prod_sdiff sub
    rw [←split,mul_assoc,list_abundance t nd (list_subset_positive sub)]
  have lo : signedTail*((1083:ℚ)/1024)≤abundance T := by
    have bound := prime_price361_abundance_lower_32 D ids pr lower price
    norm_num [signedTail] at bound ⊢
    linarith [bound]
  have hi : abundance T≤((1083:ℚ)/1024)/signedTail := by
    have bound := prime_price361_abundance_cap D ids pr p2 price
    norm_num [signedTail] at bound ⊢
    linarith [bound]
  obtain ⟨a,b⟩:=interval_consistent (show 0<(1024:ℕ) by decide)
    (show 0<Price361Cut.D by decide) level mass (price361_cut_tail D cheap price t nd eq) lo hi
  exact by simp only [Price361Cut.excess,decide_eq_false a,decide_eq_false b,Bool.false_or]

def price361RemainingCuts : List (List ℕ) :=
  Price361Cut.cuts.filter (fun t => t != commonSupplierList false && t != commonSupplierList true)

/-- The ordinary-prime set below 131072 in this price case is one of ten
explicit sets. The two common-supplier configurations have been excluded. -/
theorem price361_cut_classification {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pr : d.Prime) (other : d≠7) (lower : 32≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361)
    (has31 : 31∈blockForest n S d) :
    ∃cut∈price361RemainingCuts,cut.toFinset=(blockForest n S d).filter (·<131072) := by
  classical
  let T := blockForest n S d
  let U := T.filter (·<131072)
  have p2 : d≠2 := by omega
  have small (r : ℕ) (rm : r∈U) : r∈pool:=List.mem_toFinset.mp
    (price361_cut_cover D big h13 ids pr.one_lt price r (mem_filter.mp rm).1 (mem_filter.mp rm).2)
  have kids (r : ℕ) (rm : r∈U) (q : ℕ) (qm : q∈pool) (e : links r q=true) : q∈U ∧ q<r := by
    obtain ⟨qp,q2,qs⟩:=price361_cut_pool_properties q qm
    obtain ⟨qt,lt⟩:=pool_child D (mem_filter.mp rm).1 qp q2 qs e
    exact ⟨mem_filter.mpr ⟨qt,lt.trans (mem_filter.mp rm).2⟩,lt⟩
  have uniq (r : ℕ) (rm : r∈U) (s : ℕ) (sm : s∈U) (q : ℕ) (qm : q∈pool) :=
    pool_unique D (mem_filter.mp rm).1 (mem_filter.mp sm).1
      (price361_cut_pool_properties q qm).1 (price361_cut_pool_properties q qm).2.1 (price361_cut_pool_properties q qm).2.2
  have spend (t : List ℕ) (nd : t.Nodup) (inc : t.toFinset⊆U) : paid t∣361 := by
    have sub : t.toFinset⊆T := inc.trans (filter_subset _ _)
    have pay:=list_gcd_product D t nd sub
    change (t.map (fun r => Nat.gcd (oddPrice S (blockForest n S d)) (r+1))).prod=oddPrice S t.toFinset at pay
    rw [price] at pay
    have paidEq : paid t=oddPrice S t.toFinset := pay
    rw [paidEq,←price]
    exact subset_price_dvd sub
  have required (q : ℕ) (flag : Price361Cut.required q=true) : q∈U := by
    simp only [Price361Cut.required,Bool.or_eq_true,beq_iff_eq] at flag
    rcases flag with (rfl|rfl)|rfl
    · exact mem_filter.mpr ⟨has31,by decide⟩
    · exact mem_filter.mpr ⟨(binary_owns_31_pair D big h13 ids pr.pos has31).1,by decide⟩
    · exact mem_filter.mpr ⟨price361_requires_127 D big h13 ids pr other cheap price has31,by decide⟩
  have prefixOK (t : List ℕ) (nd : t.Nodup) (inc : t.toFinset⊆U) : Price361Cut.above t=false :=
    no_overfull_prefix (prime_price361_abundance_cap D ids pr p2 price).le t nd
      (inc.trans (filter_subset _ _))
  obtain ⟨t,nd,eq,done⟩ := extract_price361_cut_leaf U small (by decide +kernel)
    kids uniq spend required prefixOK Price361Cut.checkedWalk
  have a := variable_anchor D big h13 ids pr.one_lt (by decide : 128≤131072) t eq
  have anchor : Price361Cut.anchored t=true := a
  have no := price361_cut_not_excess D ids pr p2 lower cheap price t nd eq
  have present : Price361Cut.cuts.contains t.reverse=true := by
    simpa only [Price361Cut.finish,anchor,Bool.not_true,no,Bool.false_or] using done
  have belongs := List.contains_iff_mem.mp present
  have setEq : t.reverse.toFinset=U := by simpa only [List.toFinset_reverse] using eq
  have excluded (extra : Bool) : t.reverse≠commonSupplierList extra := by
    intro e
    apply price361_excludes_common_supplier_cuts D ids pr lower cheap price extra
    exact setEq.symm.trans (congrArg List.toFinset e)
  refine ⟨t.reverse,List.mem_filter.mpr ⟨belongs,?_⟩,setEq⟩
  simp [excluded false,excluded true]

theorem price361_remaining_cut_count : price361RemainingCuts.length=10 := by decide +kernel

end FiveSeedForest

#print axioms FiveSeedForest.price361_cut_classification
#print axioms FiveSeedForest.price361_remaining_cut_count
