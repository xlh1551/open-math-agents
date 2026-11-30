import FiveBinaryCertifiedPrices
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

private theorem bounded_centers : ∀C∈finiteCenters [1,7],(1/2:ℚ)≤C ∧ C≤2 := by decide +kernel
private theorem two_table : ∀p∈priceWords 2,11≤p → ∀C∈finiteCenters [1,7],∀t : Fin 15,
    (4095/4096:ℚ)*C*2^t.val≤p → (162/161:ℚ)*C*2^t.val≤(4095/4096:ℚ)*p := by decide +kernel

theorem two_charge_premium {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (gt : 1<d) (few : oddCost S (blockForest n S d)≤2) :
    (162/161:ℚ)≤abundance (blockForest n S d) := by
  apply finite_price_premium (N:=13) D ids gt few [1,7] _ (4095/4096:ℚ) (162/161:ℚ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) bounded_centers (by norm_num) two_table
  intro i im low
  have m:=index_residue_six D i ((Nat.dvd_of_mem_divisors im).trans ids)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem at_most_sixty_five_double {n : ℕ} {S J : Finset ℕ} (D : Data n S)
    (ids : ∀d∈J,d∣padicValNat 2 n) (gt : ∀d∈J,1<d) (few : ∀d∈J,oddCost S (blockForest n S d)≤2) :
    J.card≤65 := by
  have weight : (162/161:ℚ)^J.card≤∏d∈J,abundance (blockForest n S d) := by
    rw [←prod_const]
    exact prod_le_prod (fun _ _ => by norm_num) (fun d m => two_charge_premium D (ids d m) (gt d m) (few d m))
  have cap:=weight.trans_lt (proper_forest_product D ids gt)
  by_contra! big
  have h:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤162/161) (show 66≤J.card by omega)
  have contradiction : (3/2:ℚ)<(162/161)^66 := by norm_num
  linarith

theorem triple_divisor_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    3*((padicValNat 2 n).divisors.card-1)≤82+∑s∈S,n.factorization s := by
  classical
  let a:=padicValNat 2 n
  let J:=a.divisors.erase 1
  let cost (d : ℕ):=oddCost S (blockForest n S d)
  let singles:=J.filter (fun d => cost d=1)
  let cheap:=J.filter (fun d => cost d≤2)
  have res:=D.residue
  have ap : 0<a := by dsimp [a];omega
  have ids (d : ℕ) (m : d∈J) := Nat.dvd_of_mem_divisors (mem_of_mem_erase m)
  have gt (d : ℕ) (m : d∈J) : 1<d := by
    obtain ⟨ne,mem⟩:=mem_erase.mp m
    have pos:=Nat.pos_of_mem_divisors mem
    omega
  have positive (d : ℕ) (m : d∈J) : 0<cost d := by
    obtain ⟨s,sm,h⟩:=all_nontrivial_blocks_paid D (ids d m) (gt d m)
    exact h.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) sm)
  have s17:=at_most_seventeen_single (J:=singles) D (fun d m => ids d (mem_filter.mp m).1)
    (fun d m => gt d (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)
  have c65:=at_most_sixty_five_double (J:=cheap) D (fun d m => ids d (mem_filter.mp m).1)
    (fun d m => gt d (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)
  have cover : J.card*3≤(∑d∈J,cost d)+singles.card+cheap.card := by
    rw [←sum_const_nat (s:=J) (m:=3) (f:=fun _ : ℕ => 3) (fun _ _ => rfl)]
    dsimp only [singles,cheap]
    rw [card_filter,card_filter,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro d dm
    have pos:=positive d dm
    split_ifs <;> omega
  have total:=total_odd_cost D ids
  change (∑d∈J,cost d)≤_ at total
  have count:=card_erase_add_one (Nat.one_mem_divisors.mpr ap.ne')
  change J.card+1=a.divisors.card at count
  change 3*(a.divisors.card-1)≤_
  omega
end FiveSeedForest
#print axioms FiveSeedForest.two_charge_premium
#print axioms FiveSeedForest.at_most_sixty_five_double
#print axioms FiveSeedForest.triple_divisor_budget
