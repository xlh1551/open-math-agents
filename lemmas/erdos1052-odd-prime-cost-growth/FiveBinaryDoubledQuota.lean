import FiveBinarySingleCost
namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 3000000

theorem proper_forest_product {n : ℕ} {S J : Finset ℕ} (D : Data n S)
    (ids : ∀d∈J,d∣padicValNat 2 n) (gt : ∀d∈J,1<d) :
    (∏d∈J,abundance (blockForest n S d))<3/2 := by
  classical
  let U:=J.biUnion (blockForest n S)
  have pairwise : Set.PairwiseDisjoint (↑J) (blockForest n S) :=
    fun i im j jm ne => block_forests_disjoint D (ids i im) (ids j jm) ne
  have factor : abundance U=∏d∈J,abundance (blockForest n S d) := prod_biUnion pairwise
  have res:=D.residue
  have od:=Nat.odd_iff.mpr (by omega : padicValNat 2 n%2=1)
  have d3 : 3∣2^(padicValNat 2 n)+1 := OddFiveSeeds.odd_divisor_seed (b:=2) od (one_dvd _)
  have om : 3∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨by decide,to_n (by decide : Nat.Prime 3) (by decide) (d3.trans (seed D)),D.perfect.2.ne'⟩,by decide,outside_actual D (by decide)⟩
  have first : block 1=3 := by norm_num [block,Polynomial.cyclotomic_two]
  have root : 3∈blockForest n S 1 := mem_filter.mpr ⟨om,3,om,first ▸ dvd_refl _,Relation.ReflTransGen.refl⟩
  have miss : 3∉U := by
    intro hit
    obtain ⟨d,dm,inD⟩:=mem_biUnion.mp hit
    exact disjoint_left.mp (block_forests_disjoint D (one_dvd _) (ids d dm) (gt d dm).ne) root inD
  have sub : U⊆ordinary n S := by
    intro r m
    obtain ⟨d,_,dm⟩:=mem_biUnion.mp m
    exact (mem_filter.mp dm).1
  have inc := insert_subset om sub
  have bound : abundance (insert 3 U)≤abundance (ordinary n S) := by
    apply prod_le_prod_of_subset_of_one_le inc
    · intro _ _;positivity
    · intro q _ _;exact le_add_of_nonneg_right (by positivity)
  have stop:=bound.trans_lt (ordinary_abundance_lt_two D)
  unfold abundance at stop
  rw [prod_insert miss] at stop
  change (1+1/((3:ℕ):ℚ))*abundance U<2 at stop
  norm_num only [Nat.cast_ofNat,show (1+1/3:ℚ)=4/3 by norm_num] at stop
  rw [←factor]
  linarith

theorem at_most_seventeen_single {n : ℕ} {S J : Finset ℕ} (D : Data n S)
    (ids : ∀d∈J,d∣padicValNat 2 n) (gt : ∀d∈J,1<d)
    (ones : ∀d∈J,oddCost S (blockForest n S d)=1) : J.card≤17 := by
  have bound : (4059/3968:ℚ)^J.card≤∏d∈J,abundance (blockForest n S d) := by
    rw [←prod_const]
    exact prod_le_prod (fun _ _ => by norm_num) (fun d m => single_cost_abundance D (ids d m) (gt d m) (ones d m))
  have cap:=bound.trans_lt (proper_forest_product D ids gt)
  by_contra! many
  have pow:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤4059/3968) (show 18≤J.card by omega)
  have test : (3/2:ℚ)<(4059/3968:ℚ)^18 := by decide +kernel
  exact (test.trans_le pow).asymm cap

theorem total_odd_cost {n : ℕ} {S J : Finset ℕ} (D : Data n S)
    (ids : ∀d∈J,d∣padicValNat 2 n) :
    (∑d∈J,oddCost S (blockForest n S d))≤∑s∈S,n.factorization s := by
  unfold oddCost
  rw [sum_comm]
  apply sum_le_sum
  intro s sm
  have cap:=total_block_charge (s:=s) D ids
  obtain ⟨sp,s2,_⟩:=(D.repeated s).mp sm
  have no : ¬s∣2 := fun h => s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp h)
  simpa only [Nat.factorization_mul (by decide : 2≠0) D.perfect.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no,zero_add] using cap

/-- All but at most seventeen nontrivial divisor components spend at least two
odd prime occurrences, counted with multiplicity. -/
theorem doubled_divisor_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    2*((padicValNat 2 n).divisors.card-1)≤17+∑s∈S,n.factorization s := by
  classical
  let a:=padicValNat 2 n
  let J:=a.divisors.erase 1
  let cost (d : ℕ):=oddCost S (blockForest n S d)
  let L:=J.filter (fun d => cost d=1)
  have sub : L⊆J := filter_subset _ _
  have res:=D.residue
  have ap : 0<a := by dsimp [a];omega
  have ids (d : ℕ) (m : d∈J) := Nat.dvd_of_mem_divisors (mem_of_mem_erase m)
  have gt (d : ℕ) (m : d∈J) : 1<d := by
    obtain ⟨ne,mem⟩:=mem_erase.mp m
    have pos:=Nat.pos_of_mem_divisors mem
    omega
  have lo (d : ℕ) (m : d∈J) : 1≤cost d := by
    obtain ⟨s,sm,h⟩:=all_nontrivial_blocks_paid D (ids d m) (gt d m)
    exact (show 1≤charge (blockForest n S d) s by omega).trans (single_le_sum (fun _ _ => Nat.zero_le _) sm)
  have few:=at_most_seventeen_single (J:=L) D (fun d m => ids d (sub m)) (fun d m => gt d (sub m)) (fun _ m => (mem_filter.mp m).2)
  have l : L.card=∑d∈L,cost d := (sum_const_nat (s:=L) (m:=1) (f:=cost) (fun _ m => (mem_filter.mp m).2)).trans (Nat.mul_one _ ) |>.symm
  have h : (J\L).card*2≤∑d∈J\L,cost d := by
    rw [←sum_const_nat (s:=J\L) (f:=fun _ : ℕ => 2) (m:=2) (fun _ _ => rfl)]
    apply sum_le_sum
    intro d dm
    obtain ⟨m,abs⟩:=mem_sdiff.mp dm
    have one:=lo d m
    have ne : cost d≠1 := fun h => abs (mem_filter.mpr ⟨m,h⟩)
    omega
  have card:=(card_sdiff_add_card_eq_card sub)
  have sum : (∑d∈J\L,cost d)+(∑d∈L,cost d)=∑d∈J,cost d := sum_sdiff sub
  have total : (∑d∈J,cost d)≤_ := total_odd_cost D ids
  have count:=card_erase_add_one (Nat.one_mem_divisors.mpr ap.ne')
  change J.card+1=a.divisors.card at count
  change 2*(a.divisors.card-1)≤_
  omega
end FiveSeedForest
#print axioms FiveSeedForest.proper_forest_product
#print axioms FiveSeedForest.at_most_seventeen_single
#print axioms FiveSeedForest.doubled_divisor_budget
