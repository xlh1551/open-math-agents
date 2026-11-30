import FivePrice361TailHeadBounds
import FivePrice361PreciseAbundance
import FiveBinaryLocalGcdPayments

namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def commonSupplierList (extra : Bool) : List ℕ :=
  if extra then [31,61,127,11551,15493,131071] else [31,61,127,11551,15493]
def commonSupplierCut (extra : Bool) : Finset ℕ := (commonSupplierList extra).toFinset

private theorem terminal_children_in_smallHeads {n F r : ℕ} {S : Finset ℕ} (D : Data n S)
    {B : ℕ} (term : let T:=forest (ordinary n S) F; r∈terminals (T\T.filter (·<B))) :
    ordinaryChildren n S r⊆smallHeads ((forest (ordinary n S) F).filter (·<B)) := by
  classical
  let T:=forest (ordinary n S) F
  let U:=T.filter (·<B)
  let R:=T\U
  change r∈terminals R at term
  have rp := mem_filter.mp term
  have rt := (mem_sdiff.mp rp.1).1
  have ro : r∈ordinary n S := (mem_filter.mp rt).1
  intro q qc
  have edges := mem_filter.mp qc
  have qt : q∈T := child_in_forest rt qc
  have qu : q∈U := by
    by_contra no
    exact rp.2 q (mem_sdiff.mpr ⟨qt,no⟩) edges.2
  refine mem_filter.mpr ⟨qu,?_⟩
  intro s su dv
  have st : s∈T := (mem_filter.mp su).1
  have so : s∈ordinary n S := (mem_filter.mp st).1
  obtain ⟨qm,q2,qs⟩ := mem_filter.mp edges.1
  have ne : r≠s := fun e => (mem_sdiff.mp rp.1).2 (e.symm ▸ su)
  exact separated D (mem_filter.mp ro).1 (mem_filter.mp so).1 ne
    (Nat.prime_of_mem_primeFactors qm) q2 qs
    (show q∣sourceFactor n r by rw [ordinary_factor D ro]; exact edges.2)
    (show q∣sourceFactor n s by rwa [ordinary_factor D so])

private theorem core_deficit_clash (extra : Bool) {A U R : ℚ}
    (ab : (1083:ℚ)/1024*(4294967295/4294967296)≤A)
    (small : U=abundance (commonSupplierCut extra))
    (split : A=R*U) (rp : 0<R)
    (tail : 1-1/R≤2*(1/524286+8/(21*(2:ℚ)^21)+
         ∑q∈smallHeads (commonSupplierCut extra),1/((price361HeadFloor q:ℚ)-1))) :
    False := by
  have tail' := (le_div_iff₀ rp).mp (show 1/R ≥
    1-2*(1/524286+8/(21*(2:ℚ)^21)+
         ∑q∈smallHeads (commonSupplierCut extra),1/((price361HeadFloor q:ℚ)-1)) by linarith)
  have headsFalse : smallHeads (commonSupplierCut false)=({11551,15493}:Finset ℕ) := by decide +kernel
  have headsTrue : smallHeads (commonSupplierCut true)=({11551,15493,131071}:Finset ℕ) := by decide +kernel
  cases extra
  · rw [headsFalse] at tail'
    norm_num [commonSupplierCut,commonSupplierList,abundance,Finset.prod_insert] at small
    norm_num [price361HeadFloor,Finset.sum_insert] at tail'
    rw [split,small] at ab
    linarith only [ab,tail']
  · rw [headsTrue] at tail'
    norm_num [commonSupplierCut,commonSupplierList,abundance,Finset.prod_insert] at small
    norm_num [price361HeadFloor,Finset.sum_insert] at tail'
    rw [split,small] at ab
    linarith only [ab,tail']

/-- Both common-supplier configurations at cutoff 131072 are inconsistent
with the abundance required by price 361. -/
theorem price361_excludes_common_supplier_cuts {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (lower : 32≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361) (extra : Bool) :
    (blockForest n S d).filter (·<131072) ≠ commonSupplierCut extra := by
  classical
  intro eq
  let T:=blockForest n S d
  let U:=T.filter (·<131072)
  let R:=T\U
  have sub : U⊆T := filter_subset _ _
  have nd : (commonSupplierList extra).Nodup := by cases extra <;> decide
  change U=commonSupplierCut extra at eq
  have US : (commonSupplierList extra).toFinset⊆forest (ordinary n S) (block d) := by
    change commonSupplierCut extra ⊆ T
    rw [←eq]
    exact sub
  have pay := list_gcd_product D (commonSupplierList extra) nd US
  change ((commonSupplierList extra).map (fun r => Nat.gcd (oddPrice S T) (r+1))).prod=
    oddPrice S (commonSupplierCut extra) at pay
  rw [show oddPrice S T=361 from price] at pay
  have paid : ((commonSupplierList extra).map (fun r => Nat.gcd 361 (r+1))).prod=361 := by
    cases extra <;> decide +kernel
  rw [paid,←eq] at pay
  have tailCost := two_cost_remaining D sub cheap
  change oddCost S R≤remainingTwo (oddPrice S U) at tailCost
  have free : oddCost S R=0 := by rw [←pay] at tailCost; exact Nat.eq_zero_of_le_zero tailCost
  have noOther : smallHeads U⊆price361TailHeads := by
    change U=commonSupplierCut extra at eq
    rw [eq]
    cases extra <;> decide +kernel
  let W (q : ℕ) : ℚ := 1/((price361HeadFloor q:ℚ)-1)
  have wpos (q : ℕ) : 1<(price361HeadFloor q:ℚ) := by
    by_cases a : q=11551 <;> by_cases b : q=15493 <;> simp [price361HeadFloor,a,b]
  have nonneg (q : ℕ) (_ : q∈smallHeads U) : 0≤W q := one_div_nonneg.mpr (sub_nonneg.mpr (wpos q).le)
  have allowance (r : ℕ) (rt : r∈terminals R) (q : ℕ) (qs : q∈smallHeads U) (dv : q∣r+1) :
      weight r≤W q := by
    have rr : r∈R := (mem_filter.mp rt).1
    have rmem : r∈T := (mem_sdiff.mp rr).1
    have rlo : 131072≤r := by
      by_contra! hi
      exact (mem_sdiff.mp rr).2 (mem_filter.mpr ⟨rmem,hi⟩)
    have qo : q∈ordinary n S := (mem_filter.mp (sub (mem_filter.mp qs).1)).1
    have qc : q∈ordinaryChildren n S r := mem_filter.mpr ⟨qo,dv⟩
    have children : ordinaryChildren n S r⊆smallHeads U := terminal_children_in_smallHeads D (B:=131072) rt
    have pay := single_le_sum (f:=fun z => oddCost S {z}) (fun z _ => Nat.zero_le _) rr
    rw [←cost_by_vertex,free] at pay
    have bound := price361_pure_head_floor D (mem_filter.mp rmem).1 rlo (Nat.eq_zero_of_le_zero pay)
      qc (children.trans noOther)
    have rat : (price361HeadFloor q:ℚ)≤r := by exact_mod_cast bound
    exact one_div_le_one_div_of_le (sub_pos.mpr (wpos q)) (sub_le_sub_right rat 1)
  have tail := small_forest_tail_weighted_envelope (F:=block d) (b:=17) D (by decide) W
    (1/524286+8/(21*(2:ℚ)^21)) (fun L h => mersenne_weight_above_17 h)
  have cap := tail nonneg allowance
  change 1-1/abundance R≤2*((oddCost S R:ℚ)/((2:ℚ)^17-1) + 
      (1/524286+8/(21*(2:ℚ)^21)) + ∑q∈smallHeads U,W q) at cap
  rw [free] at cap
  change U=commonSupplierCut extra at eq
  rw [eq] at cap
  simp only [Nat.cast_zero,zero_div,zero_add] at cap
  have split : abundance T=abundance R*abundance U := (prod_sdiff sub).symm
  have positive : 0<abundance R := prod_pos (fun r _ => by positivity)
  exact core_deficit_clash extra (prime_price361_abundance_lower_32 D ids pr lower price)
    (congrArg abundance eq) split positive (by simpa only [W] using cap)

end FiveSeedForest

#print axioms FiveSeedForest.price361_excludes_common_supplier_cuts
