import EchinopsHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

def ecpU (b : Bool) (m M : ℕ) : ℚ :=
  (M:ℚ)/2^m * (if b then (122*32*62)/(121*31*61) else 1)

abbrev ecpTests (b : Bool) (v : ChvVector) (X : Finset ℕ) : Prop :=
  let M := chvProduct 53 v
  let m := Nat.log2 M + 1
  let U := ecpU b m M
  let r := arnRatio X
  let d := m - (if b then 20 else 14) - (∑ q ∈ X, branchCost q)
  (∑ q ∈ X, branchCost q) + (if b then 20 else 14) ≤ m ∧
    U < r ∧ r*(58000/58001)^(d+9) ≤ U*(1+1/2^500) ∧
    ((U/r).den * (2^20)^d ≤ 2^207 → 1 ≤ d ∧
      r*(58000/58001)^(d-1)*(1048576/1048577)^10 ≤ U*(1+1/2^500))

theorem ecp_drop (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    clvDrop b ⊆ csmJ n S (deuBig n S) := by
  unfold clvDrop
  split_ifs with on
  · obtain ⟨_, mid, last, _⟩ := ctn_chain D (hb.mp on)
    have out : 31 ∉ S ∧ 61 ∉ S := by rcases D.shape with h|h <;> rw [h] <;> decide
    have no31 : 31 ∉ deuBig n S := fun m => (by decide : ¬58000 ≤ 31) (mem_filter.mp m).2
    have no61 : 61 ∉ deuBig n S := fun m => (by decide : ¬58000 ≤ 61) (mem_filter.mp m).2
    exact insert_subset (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨last, out.1⟩, no31⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mid, out.2⟩, no61⟩))
  exact empty_subset _

/-- The shifts of the ordinary primes below the cutoff are charged exactly.
Each larger ordinary prime and each repeated base costs at least one. -/
theorem ecp_budget (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    (∑ q ∈ csmW n S b (deuBig n S), branchCost q) + (if b then 6 else 0) +
      (5 + (deuBig n S).card) ≤ padicValNat 2 n+1-charge (sourceForest n S 2) 2 := by
  let P := deuBig n S
  let J := csmJ n S P
  have sub : J ⊆ crdOutside n S := sdiff_subset.trans sdiff_subset
  have hit : 2^((∑ q ∈ csmW n S b P, branchCost q)+(if b then 6 else 0)) ∣
      ∏ q ∈ J, (crdPower n q+1) := by
    rw [←prod_sdiff (ecp_drop D hb), pow_add]
    exact mul_dvd_mul (csm_shift D b P) (csm_pair_shift D hb)
  have cover : S ∪ P ⊆ crdOutside n S \ J := by
    intro q m
    rcases mem_union.mp m with sm|pm
    · exact mem_sdiff.mpr ⟨crd_cover D sm, fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 sm⟩
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp pm).1).1, fun h => (mem_sdiff.mp h).2 pm⟩
  have dis : Disjoint S P := disjoint_left.mpr fun _ sm pm =>
    (mem_sdiff.mp (mem_filter.mp pm).1).2 sm
  have five : S.card = 5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  have le := card_le_card cover
  rw [card_union_of_disjoint dis, five] at le
  exact (Nat.add_le_add_left le _).trans (crl_budget D sub hit)

/-- Separate the small shifted-prime ratio from the large ordinary factors
and absorb the known shifts at 11, 31 and 61 in the low case. -/
theorem ecp_ratio (D : Data n S) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    arnRatio (csmW n S b (deuBig n S)) * arnRatio (deuBig n S) =
      ecpU b m (aubOdd S T) * ∏ s ∈ cynH S b, cinGain (crdPower n s) := by
  intro T m
  let P := deuBig n S
  let X := csmW n S b P
  let G := fun s => cinGain (crdPower n s)
  have split : arnRatio (csmJ n S P) * arnRatio P = arnRatio (crdOutside n S \ S) :=
    prod_sdiff (show P ⊆ crdOutside n S \ S from filter_subset _ _)
  have pair : arnRatio X * cinPair b = arnRatio (csmJ n S P) := by
    have val : arnRatio (clvDrop b) = cinPair b := by
      cases b <;> norm_num [clvDrop, cinPair, arnRatio]
    rw [←val]
    exact prod_sdiff (ecp_drop D hb)
  have gain : (∏ s ∈ S, G s) =
      (if b then (122:ℚ)/121 else 1) * ∏ s ∈ cynH S b, G s := by
    cases b
    · exact (one_mul _).symm
    have sm : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
    have x11 : G 11 = 122/121 := by
      unfold G crdPower
      rw [ha.mp rfl]
      norm_num [cinGain]
    rw [←mul_prod_erase S G sm, x11]
    rfl
  have eq : (2:ℚ)^m * arnRatio (crdOutside n S \ S) =
      (aubOdd S T:ℚ) * ∏ s ∈ S, G s := cin_outside D
  rw [←split, ←pair, gain] at eq
  apply mul_left_cancel₀ (by positivity : (2:ℚ)^m ≠ 0)
  apply mul_right_cancel₀ (show cinPair b ≠ 0 by cases b <;> norm_num [cinPair])
  calc
    _ = (2:ℚ)^m * (arnRatio X * cinPair b * arnRatio P) := by
      unfold X P
      ring
    _ = _ := by
      rw [eq]
      change _ = 2^m * (ecpU b m (aubOdd S T) * ∏ s ∈ cynH S b, G s) * cinPair b
      cases b <;> norm_num [ecpU, cinPair] <;> field_simp
      ring

theorem ecp_gain (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let G := ∏ s ∈ cynH S b, cinGain (crdPower n s)
    1 < G ∧ G ≤ 1+1/2^500 := by
  intro G
  let H := cynH S b
  have count : H.card = (if b then 4 else 5) := cyn_card D b
  have greater (s : ℕ) (sm : s ∈ H) : 1 < cinGain (crdPower n s) := by
    have pos := crd_pos n (crd_cover D (cyn_sub S b sm))
    rw [cin_gain pos]
    exact lt_add_of_pos_right _ (by positivity)
  constructor
  · obtain ⟨s, sm⟩ := card_pos.mp (show 0 < H.card by rw [count]; split <;> decide)
    have nn : 1 ≤ ∏ p ∈ H.erase s, cinGain (crdPower n p) :=
      one_le_prod fun p pm => (greater p (mem_of_mem_erase pm)).le
    change 1 < ∏ p ∈ H, cinGain (crdPower n p)
    rw [←mul_prod_erase _ _ sm]
    exact (greater s sm).trans_le (le_mul_of_one_le_right (zero_le_one.trans (greater s sm).le) nn)
  have le : G ≤ ∏ _s ∈ H, (1+(1:ℚ)/2^2048) := by
    apply prod_le_prod (fun _ _ => by unfold cinGain; positivity)
    intro p pm
    simpa only [Nat.cast_ofNat] using cin_upper_gain Nat.zero_lt_two (deu_height D large hb pm)
  rw [prod_const, count] at le
  exact le.trans (by split <;> decide +kernel)

#print axioms ecp_drop
#print axioms ecp_budget
#print axioms ecp_ratio
#print axioms ecp_gain

end FiveSeedForest
