import FivePrice361FurtherArithmetic
import FivePrice361ClassifiedCut
import FivePrice361PreciseAbundance
import FiveBinaryLocalGcdPayments

namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset Price361Further
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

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

private theorem further_terminal_floor {n r q : ℕ} {S : Finset ℕ} (D : Data n S)
    (m : Fin 6) (ro : r∈ordinary n S) (rlo : 131072≤r)
    (qc : q∈ordinaryChildren n S r) (children : ordinaryChildren n S r⊆heads m)
    (paid : oddPrice S {r}∣19^cost m) :
    floor m q≤r := by
  classical
  by_contra! hi
  have upper := hi.trans_le (floorsChecked m q (children qc)).2
  obtain ⟨rn,r2,rs⟩:=mem_filter.mp ro
  have rp:=Nat.prime_of_mem_primeFactors rn
  have res3:=D.simpleResidue r rn r2 (simple D rp r2 (Nat.dvd_of_mem_primeFactors rn) rs)
  have r3 : r≠3 := by omega
  have mod3 : r%3≠0 := fun h => r3 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) rp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  have odd := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have rres : r%6=1 := by omega
  let k := (r+1).factorization 2
  have kBound : k<23 := by
    have pk : 2^k≤r+1 := Nat.le_of_dvd (Nat.succ_pos _) (Nat.ordProj_dvd (r+1) 2)
    by_contra! big
    have lo : 2^23≤(2:ℕ)^k := Nat.pow_le_pow_right (by decide) big
    norm_num at lo
    omega
  have shape := vertex_factor D ro
  let C := ordinaryChildren n S r
  have pd : oddPrice S {r}∈((19:ℕ)^cost m).divisors :=
    Nat.mem_divisors.mpr ⟨paid,pow_ne_zero _ (by decide)⟩
  have cert := arithmetic_table m C (mem_powerset.mpr children) q qc _ pd ⟨k,kBound⟩
  change r+1=2^k*oddPrice S {r}*(∏c∈C,c) at shape
  have eq : 2^k*oddPrice S {r}*(∏c∈C,c)-1=r := by omega
  dsimp only at cert
  rw [eq] at cert
  obtain ⟨⟨v,b⟩,vm,beq⟩ := List.any_eq_true.mp (cert rlo rres hi)
  have veq : v=r := beq_iff_eq.mp beq
  have witness := of_decide_eq_true (List.all_eq_true.mp (witnessesChecked m) (v,b) vm)
  change 1<b ∧ b<v ∧ b∣v at witness
  rw [veq] at witness
  rcases (Nat.dvd_prime rp).mp witness.2.2 with one | whole <;> omega

private theorem further_deficit_clash (m : Fin 6) {A U R : ℚ}
    (ab : (1083:ℚ)/1024*(4294967295/4294967296)≤A)
    (small : U=abundance (cutList m).toFinset)
    (split : A=R*U) (rp : 0<R)
    (tail : 1-1/R≤2*(price361PaidAllowance (cost m)+(1/524286+8/(21*(2:ℚ)^21))+
       ∑q∈heads m,1/((floor m q:ℚ)-1))) : False := by
  let cap : ℚ := 2*(price361PaidAllowance (cost m)+(1/524286+8/(21*(2:ℚ)^21))+
       ∑q∈heads m,1/((floor m q:ℚ)-1))
  have tail' := (le_div_iff₀ rp).mp (show (1-cap)≤1/R by
    change 1-1/R≤cap at tail
    linarith only [tail])
  change (1-2*(price361PaidAllowance (cost m)+(1/524286+8/(21*(2:ℚ)^21))+
       ∑q∈heads m,1/((floor m q:ℚ)-1)))*R≤1 at tail'
  fin_cases m <;>
    norm_num [cutList,heads,floor,cost,price361PaidAllowance,abundance,
      Finset.prod_insert,Finset.sum_insert] at small tail' <;>
    rw [split,small] at ab <;> linarith only [ab,tail']

/-- Six of the ten classified small cuts contradict the abundance
requirement after accounting for the odd payment of the remaining primes. -/
theorem price361_excludes_six_further_cuts {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (lower : 32≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361) (m : Fin 6) :
    (blockForest n S d).filter (·<131072) ≠ (cutList m).toFinset := by
  classical
  intro eq
  let T:=blockForest n S d
  let U:=T.filter (·<131072)
  let R:=T\U
  change U=(cutList m).toFinset at eq
  have sub : U⊆T := filter_subset _ _
  have nd : ∀m : Fin 6, (cutList m).Nodup := by decide +kernel
  have US : (cutList m).toFinset⊆forest (ordinary n S) (block d) := eq ▸ sub
  have pay := list_gcd_product D (cutList m) (nd m) US
  change ((cutList m).map (fun r => Nat.gcd (oddPrice S T) (r+1))).prod=oddPrice S (cutList m).toFinset at pay
  rw [show oddPrice S T=361 from price,←eq] at pay
  let u := ((cutList m).map (fun r => Nat.gcd 361 (r+1))).prod
  have budgetSpec : ∀m : Fin 6,
      let p := ((cutList m).map (fun r => Nat.gcd 361 (r+1))).prod
      remainingTwo p=cost m ∧ 19^cost m*p=361 ∧ p≠0 ∧ cost m≤2 := by decide +kernel
  obtain ⟨quota,product,positive,limit⟩ := budgetSpec m
  change u=oddPrice S U at pay
  have budget : oddCost S R≤cost m := by
    have localBudget := two_cost_remaining D sub cheap
    change oddCost S R≤remainingTwo (oddPrice S U) at localBudget
    rwa [←pay,quota] at localBudget
  have splitPayments : oddPrice S R*oddPrice S U=361 := by
    rw [←price,←price_by_vertex S R,←price_by_vertex S U,←price_by_vertex S T]
    exact prod_sdiff sub
  have rest : oddPrice S R=19^cost m := by
    rw [←pay,←product] at splitPayments
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero positive) splitPayments
  have hds : smallHeads U=heads m := by
    rw [eq]
    exact (show ∀m : Fin 6, smallHeads (cutList m).toFinset=heads m by decide +kernel) m
  let W (q : ℕ) : ℚ := 1/((floor m q:ℚ)-1)
  have pos (q : ℕ) (qm : q∈smallHeads U) : 1<(floor m q:ℚ) := by
    rw [hds] at qm
    exact_mod_cast (floorsChecked m q qm).1
  have nonneg (q : ℕ) (qm : q∈smallHeads U) : 0≤W q :=
    one_div_nonneg.mpr (sub_nonneg.mpr (pos q qm).le)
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
    rw [hds] at children
    have p : oddPrice S {r}∣19^cost m := rest ▸ subset_price_dvd (singleton_subset_iff.mpr rr)
    have bound := further_terminal_floor D m (mem_filter.mp rmem).1 rlo qc children p
    have rat : (floor m q:ℚ)≤r := by exact_mod_cast bound
    exact one_div_le_one_div_of_le (sub_pos.mpr (pos q qs)) (sub_le_sub_right rat 1)
  have tail := price361_tail_weighted (F:=block d) D price limit W budget nonneg allowance
  change 1-1/abundance R ≤ 2*(price361PaidAllowance (cost m)+(1/524286+8/(21*(2:ℚ)^21))+
    ∑q∈smallHeads U,W q) at tail
  rw [hds] at tail
  have split : abundance T=abundance R*abundance U := (prod_sdiff sub).symm
  have rp : 0<abundance R := prod_pos (fun r _ => by positivity)
  exact further_deficit_clash m (prime_price361_abundance_lower_32 D ids pr lower price)
    (congrArg abundance eq) split rp tail


def price361FinalCuts : List (List ℕ) :=
  price361RemainingCuts.filter (fun t => !(List.ofFn cutList).contains t)

theorem price361_final_cut_count : price361FinalCuts.length=4 := by decide +kernel

/-- The ordinary-prime configuration in the price-361 case is one of
four explicit possibilities below the cutoff. -/
theorem price361_four_cut_classification {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pr : d.Prime) (other : d≠7) (lower : 32≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361)
    (has31 : 31∈blockForest n S d) :
    ∃cut∈price361FinalCuts,cut.toFinset=(blockForest n S d).filter (·<131072) := by
  obtain ⟨t,tm,eq⟩ := price361_cut_classification D big h13 ids pr other lower cheap price has31
  refine ⟨t,List.mem_filter.mpr ⟨tm,?_⟩,eq⟩
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  intro present
  obtain ⟨m,hm⟩ := List.mem_ofFn.mp present
  exact price361_excludes_six_further_cuts D ids pr lower cheap price m (hm ▸ eq.symm)

end FiveSeedForest

#print axioms FiveSeedForest.price361_excludes_six_further_cuts
#print axioms FiveSeedForest.price361_four_cut_classification
#print axioms FiveSeedForest.price361_final_cut_count
