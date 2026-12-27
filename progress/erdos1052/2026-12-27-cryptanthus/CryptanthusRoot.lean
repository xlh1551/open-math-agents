import CrownvetchComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s : ℕ} {S L R : Finset ℕ} {a b : Bool}

theorem cyp_window (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 10) :
    let m := padicValNat 2 n + 1 - charge (sourceForest n S 2) 2
    35 ≤ m ∧ m ≤ 64 := by
  intro m
  have bounds := crs_limits D (sourceForest n S 2)
  rw [cost] at bounds
  obtain ⟨lo, hi⟩ := crs_price D
  have first : 2^34 < 2^m := lt_of_le_of_lt
    (le_trans (by decide : 2^34 ≤ 11^10) bounds.1) lo
  have last : 2^m < 2^65 := hi.trans_le ((Nat.mul_le_mul_left 2 bounds.2).trans
    (by decide : 2*79^10 ≤ 2^65))
  exact ⟨(Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp first,
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp last)⟩

/-- At most 59 ordinary outside bases and 64 binary places can supply the
shift. Each shift of a high base therefore needs a root of size at least 90000. -/
theorem cyp_root (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 10)
    (sm : s ∈ S) (high : 256 ∣ n.factorization s)
    (height : 2^1045 ≤ crdPower n s) :
    ∃ q ∈ crdOutside n S, q ∉ S ∧ 90000 ≤ crdPower n q ∧ q ∣ crdPower n s+1 := by
  let O := crdOutside n S
  let F := crdPower n s+1
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  let L := O.filter fun p => p ∣ F
  have pr (p : ℕ) (pm : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  obtain ⟨sub, count, _, eq⟩ := crd_range D
  have cap : m ≤ 64 := (cyp_window D cost).2
  have five : S.card = 5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  have away : L ⊆ O \ S := by
    intro p h
    obtain ⟨po, ph⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨po, fun ps => crs_avoid D high ps ph⟩
  have bound : L.card ≤ 59 := by
    have total : O.card ≤ 64 := count.trans cap
    have split : (O \ S).card + S.card = O.card := card_sdiff_add_card_eq_card sub
    exact (card_le_card away).trans (by omega)
  have div : F ∣ 2^m * ∏ p ∈ O, crdPower n p := by
    rw [←eq]
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun p => crdPower n p+1) (sub sm)) _
  have hit : F ∣ 2^m * ∏ p ∈ L, crdPower n p := crs_supply O pr div
  by_contra! bad
  have small (p : ℕ) (pm : p ∈ L) : crdPower n p ≤ 90000 := by
    obtain ⟨po, ph⟩ := mem_filter.mp pm
    have out : p ∉ S := fun ps => crs_avoid D high ps ph
    exact le_of_not_gt (fun gt => bad p po out gt.le ph)
  have low : 2^1045 < F := Nat.lt_succ_of_le height
  have nz : 0 < ∏ p ∈ L, crdPower n p :=
    prod_pos (fun _ pm => crd_pos n (mem_filter.mp pm).1)
  have limit : (∏ p ∈ L, crdPower n p) ≤ (90000)^59 := calc
    _ ≤ ∏ _p ∈ L, (90000:ℕ) := prod_le_prod' small
    _ = (90000)^L.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) bound
  have up := (Nat.le_of_dvd (Nat.mul_pos (Nat.two_pow_pos m) nz) hit).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) cap) limit)
  exact low.not_ge (up.trans (by decide))

/-- Only these selected roots will be removed. The other outside vertices,
including those above the size threshold, stay in the forest. -/
def cypRoots (n : ℕ) (S : Finset ℕ) (b : Bool) (L : Finset ℕ) : Prop :=
  L.card = (if b then 4 else 5) ∧ ∀ q ∈ L,
    q ∈ crdOutside n S ∧ q ∉ S ∧ 90000 ≤ q ∧ ∃ s ∈ S, q ∣ crdPower n s+1

theorem cyp_select (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    ∃ L, cypRoots n S b L := by
  let H := if b then S.erase 11 else S
  have sub : H ⊆ S := by
    unfold H
    split
    · exact erase_subset _ _
    exact Subset.rfl
  have num : H.card = (if b then 4 else 5) := by
    unfold H
    rcases D.shape with e|e <;> rw [e] <;> cases b <;> decide
  have tall (s : ℕ) (sm : s ∈ H) :
      256 ∣ n.factorization s ∧ 2^1045 ≤ crdPower n s := by
    by_cases eq : s = 11
    · subst s
      have four : 4 ∣ n.factorization 11 := by
        by_contra miss
        rw [show H = S.erase 11 from if_pos (hb.mpr miss)] at sm
        exact notMem_erase _ _ sm
      have dv := cne_bridge D four
      exact ⟨(by decide : 256 ∣ 512).trans dv, (by decide : 2^1045 ≤ 11^512).trans
        (cin_height D (sub sm) dv)⟩
    have mem : s ∈ S.erase 11 := mem_erase.mpr ⟨eq, sub sm⟩
    exact ⟨(clv_complete D large).2.2 s mem, (by decide : 2^1045 ≤ 17^256).trans
      (csm_height D large mem)⟩
  choose! f mem out big hit using fun s (sm : s ∈ H) =>
    cyp_root D cost (sub sm) (tall s sm).1 (tall s sm).2
  have inj : Set.InjOn f ↑H := by
    intro s sm t tm same
    apply crs_distinct D (sub sm) (sub tm) (mem s sm) (out s sm) (hit s sm)
    rw [same]
    exact hit t tm
  refine ⟨H.image f, (card_image_of_injOn inj).trans num, ?_⟩
  intro q qm
  obtain ⟨s, sm, rfl⟩ := mem_image.mp qm
  have ge := big s sm
  rw [(crl_plain D (mem s sm) (out s sm)).1] at ge
  exact ⟨mem s sm, out s sm, ge, s, sub sm, hit s sm⟩

theorem cyp_drop (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypRoots n S b L) : clvDrop b ⊆ csmJ n S L := by
  unfold clvDrop
  split_ifs with on
  · obtain ⟨_, mid, last, _⟩ := ctn_chain D (hb.mp on)
    have out : 31 ∉ S ∧ 61 ∉ S := by rcases D.shape with h|h <;> rw [h] <;> decide
    have no31 : 31 ∉ L := fun m => (by decide : ¬90000 ≤ 31) (roots.2 _ m).2.2.1
    have no61 : 61 ∉ L := fun m => (by decide : ¬90000 ≤ 61) (roots.2 _ m).2.2.1
    exact insert_subset (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨last, out.1⟩, no31⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mid, out.2⟩, no61⟩))
  exact empty_subset _

/-- The separated-shift condition prevents any retained ordinary parent
from using a selected root. It also excludes the two removed suppliers
in the case where the exponent at 11 is twice an odd number. -/
theorem cyp_closed (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypRoots n S b L) : chrClosed n S (csmW n S b L) := by
  refine ⟨csm_sub D b L, ?_⟩
  intro q h p pm dv
  obtain ⟨qm, out, _, skip⟩ := csm_mem h
  obtain ⟨pn, ne, away⟩ := mem_filter.mp (mem_of_mem_erase pm)
  have pr := Nat.prime_of_mem_primeFactors pn
  have hit : p ∣ crdPower n q+1 := by rwa [(crl_plain D qm out).1]
  have po := ctn_force D pr ne qm hit
  have unique (s : ℕ) (sm : s ∈ crdOutside n S) (second : p ∣ crdPower n s+1) : q = s := by
    by_contra diff
    apply separated D (mem_sdiff.mp qm).1 (mem_sdiff.mp sm).1 diff pr ne away
    · rwa [Nat.add_comm 1]
    rwa [Nat.add_comm 1]
  have avoid (s : ℕ) (sm : s ∈ S) (second : p ∣ crdPower n s+1) : False :=
    out ((unique s (crd_cover D sm) second).symm ▸ sm)
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨po, away⟩, ?_⟩, ?_⟩
  · intro m
    obtain ⟨s, sm, second⟩ := (roots.2 p m).2.2.2
    exact avoid s sm second
  unfold clvDrop at skip ⊢
  split_ifs with on
  · have bad := hb.mp on
    obtain ⟨_, mid, _, x61, _⟩ := ctn_chain D bad
    intro m
    rcases mem_insert.mp m with eq|last
    · have step : p ∣ crdPower n 61+1 := by rw [eq, x61]; decide
      rw [if_pos on] at skip
      exact skip (mem_insert_of_mem (mem_singleton.mpr (unique 61 mid step)))
    have eq : p = 61 := mem_singleton.mp last
    have sm : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
    apply avoid 11 sm
    rw [eq]
    by_contra miss
    exact bad (cst_lift (cst_even D sm) (by decide : 61 ∣ 11^2+1) miss)
  exact notMem_empty _

theorem cyp_complement (D : Data n S) (roots : cypRoots n S b L) :
    (crdOutside n S \ csmJ n S L).card = 5 + (if b then 4 else 5) := by
  have dis : Disjoint S L := disjoint_left.mpr fun q sm lm => (roots.2 q lm).2.1 sm
  have split : crdOutside n S \ csmJ n S L = S ∪ L := by
    ext q
    constructor
    · intro m
      obtain ⟨qm, miss⟩ := mem_sdiff.mp m
      by_cases sm : q ∈ S
      · exact mem_union.mpr (Or.inl sm)
      exact mem_union.mpr (Or.inr (by
        by_contra lm
        exact miss (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨qm, sm⟩, lm⟩)))
    intro m
    rcases mem_union.mp m with sm|lm
    · exact mem_sdiff.mpr ⟨crd_cover D sm, fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 sm⟩
    exact mem_sdiff.mpr ⟨(roots.2 _ lm).1, fun h => (mem_sdiff.mp h).2 lm⟩
  have five : S.card = 5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  rw [split, card_union_of_disjoint dis, five, roots.1]

/-- The five repeated bases and each chosen root consume a binary place.
When the pair is removed, its own shifts consume six more. -/
theorem cyp_budget (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypRoots n S b L) :
    (∑ q ∈ csmW n S b L, branchCost q) + csmD b ≤
      padicValNat 2 n+1-charge (sourceForest n S 2) 2 := by
  have sub : csmJ n S L ⊆ crdOutside n S := sdiff_subset.trans sdiff_subset
  have hit : 2^((∑ q ∈ csmW n S b L, branchCost q)+(if b then 6 else 0)) ∣
      ∏ q ∈ csmJ n S L, (crdPower n q+1) := by
    rw [←prod_sdiff (cyp_drop D hb roots), pow_add]
    exact mul_dvd_mul (csm_shift D b L) (csm_pair_shift D hb)
  have pay := crl_budget D sub hit
  rw [cyp_complement D roots, Nat.add_assoc (∑ q ∈ csmW n S b L, branchCost q)] at pay
  cases b <;> exact pay

def cypTail : ℚ := 1 - 5/90000

theorem cyp_nonneg (a : Bool) : 0 ≤ cypTail * cinPair a := by
  cases a <;> norm_num [cypTail, cinPair]

theorem cyp_far (size : R.card ≤ 5) (high : ∀ q ∈ R, 90000 < q) :
    cypTail ≤ arnRatio R := by
  have small (q : ℕ) (qm : q ∈ R) : arn_weight q ≤ 1/(90000:ℚ) := by
    have lo : (90000:ℚ)+1 ≤ q := by exact_mod_cast (show 90000+1 ≤ q from high q qm)
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [lo])
  have bound : (∑ q ∈ R, arn_weight q) ≤ (5:ℚ)/90000 := by
    calc
      _ ≤ ∑ _q ∈ R, 1/(90000:ℚ) := sum_le_sum small
      _ = (R.card:ℚ)/90000 := by rw [sum_const, nsmul_eq_mul, ←mul_div_assoc, mul_one]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have deficit := arn_deficit R (fun q qm => lt_trans (by decide : 1 < (90000:ℕ)) (high q qm))
  unfold cypTail arnRatio
  linarith only [deficit, bound]

theorem cyp_pair (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypRoots n S b L) :
    arnRatio (csmJ n S L) = cinPair b * arnRatio (csmW n S b L) := by
  have val : arnRatio (clvDrop b) = cinPair b := by
    cases b <;> norm_num [clvDrop, cinPair, arnRatio]
  rw [←val, mul_comm]
  exact (prod_sdiff (f := fun r : ℕ => (r:ℚ)/(r+1)) (cyp_drop D hb roots)).symm

theorem cyp_tail (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypRoots n S b L) :
    cypTail * cinPair b * arnRatio (csmW n S b L) ≤ arnRatio (crdOutside n S \ S) := by
  have sub : L ⊆ crdOutside n S \ S := fun q h =>
    mem_sdiff.mpr ⟨(roots.2 q h).1, (roots.2 q h).2.1⟩
  have size : L.card ≤ 5 := by rw [roots.1]; split <;> decide
  have high (q : ℕ) (qm : q ∈ L) : 90000 < q := by
    obtain ⟨m, out, ge, _⟩ := roots.2 q qm
    have res := (crl_plain D m out).2.2
    omega
  have split : arnRatio (csmJ n S L) * arnRatio L =
      arnRatio (crdOutside n S \ S) := prod_sdiff sub
  rw [mul_assoc, ←cyp_pair D hb roots, ←split, mul_comm cypTail]
  exact mul_le_mul_of_nonneg_left (cyp_far size high) (prod_nonneg fun _ _ => by positivity)

theorem cyp_dyadic (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 10) :
    1+(1:ℚ)/2^padicValNat 2 n ≤ 1+1/2^30 := by
  have lo : 30 ≤ padicValNat 2 n := by
    have first : 35 ≤ padicValNat 2 n + 1 - charge (sourceForest n S 2) 2 :=
      (cyp_window D cost).1
    omega
  have le : (2:ℚ)^30 ≤ 2^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) lo
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) le)

/-- Retain the binary ratio on both sides for the tests after the first cut. -/
theorem cyp_binary (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 10) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n + 1 - charge T 2
    let r := csmRatio m (aubOdd S T)
    r ≤ arnRatio (anchorForest n S) ∧ arnRatio (anchorForest n S) ≤ r * (1+1/2^30) := by
  intro T m r
  let e := padicValNat 2 n
  let M := aubOdd S T
  let R := arnRatio (anchorForest n S)
  have pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < 11^oddCost S T) (crs_limits D T).1
  have eq : R = r * (1+1/2^e) := by
    have frac : 1+(1:ℚ)/2^e = (2^e+1)/2^e := by
      rw [add_div, div_self (by positivity : (2:ℚ)^e ≠ 0)]
    change R = (2 * (2:ℚ)^m / (3*M)) * (1+1/2^e)
    rw [frac, div_mul_div_comm, eq_div_iff (by positivity)]
    calc
      _ = (3:ℚ) * M * R * 2^e := by ring
      _ = _ := chv_identity D
  have nn : 0 ≤ r := by unfold r csmRatio; positivity
  rw [show arnRatio (anchorForest n S) = _ from eq]
  exact ⟨le_mul_of_one_le_right nn (le_add_of_nonneg_right (by positivity)),
    mul_le_mul_of_nonneg_left (cyp_dyadic D cost) nn⟩

theorem cyp_upper (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : a = true ↔ n.factorization 11 = 2) : arnRatio (clvU n S) ≤ csmU a := by
  have sm : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  have pm := (mem_sdiff.mp (crd_cover D sm)).1
  have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
    D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have lo : csmExp a ≤ n.factorization 11 := by
    unfold csmExp
    split_ifs with on
    · exact (ha.mp on).ge
    by_cases four : 4 ∣ n.factorization 11
    · exact (by decide : 6 ≤ 512).trans (Nat.le_of_dvd pos (cne_bridge D four))
    have ne := mt ha.mpr on
    have even := cst_even D sm
    omega
  rw [clv_split D, cin_identity D, csmU]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (cyp_dyadic D cost) (by norm_num))
    (csm_repeated D large lo) (prod_nonneg fun _ _ => by unfold cinGain; positivity)
    (by positivity)

theorem cyp_compare (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : a = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (roots : cypRoots n S b L) :
    cypTail * cinPair b * (arnRatio (anchorForest n S) * arnRatio (csmW n S b L)) ≤ csmU a := by
  have upper := cyp_upper D large cost ha
  rw [clv_split D] at upper
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (cyp_tail D hb roots)
    (show 0 ≤ arnRatio (anchorForest n S) from prod_nonneg fun _ _ => by positivity)).trans upper

/-- Apply a weighted lower bound for the two disjoint forests, at any
rate at least one. Only the binary index and the two flags at 11 then remain. -/
theorem cyp_complete {l z : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : a = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (roots : cypRoots n S b L) (rate : 1 ≤ l)
    (bound : z ≤ l^(∑ q ∈ csmW n S b L, branchCost q) *
      (arnRatio (anchorForest n S) * arnRatio (csmW n S b L))) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    l^csmD b * (cypTail * cinPair b * z) ≤ l^m * csmU a := by
  intro m
  let v := ∑ q ∈ csmW n S b L, branchCost q
  let G := arnRatio (anchorForest n S) * arnRatio (csmW n S b L)
  let T := cypTail * cinPair b
  have nn : 0 ≤ l := zero_le_one.trans rate
  have step : l^(v+csmD b) ≤ l^m := pow_le_pow_right₀ rate (cyp_budget D hb roots)
  have cmp : T * G ≤ csmU a := cyp_compare D large cost ha hb roots
  calc
    l^csmD b * (T * z) ≤ l^csmD b * (T * (l^v * G)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (cyp_nonneg b)) (pow_nonneg nn _)
    _ = l^(v+csmD b) * (T * G) := by rw [pow_add]; ring
    _ ≤ l^(v+csmD b) * csmU a := mul_le_mul_of_nonneg_left cmp (pow_nonneg nn _)
    _ ≤ l^m * csmU a := mul_le_mul_of_nonneg_right step (by unfold csmU; positivity)

#print axioms cyp_window
#print axioms cyp_root
#print axioms cyp_select
#print axioms cyp_drop
#print axioms cyp_closed
#print axioms cyp_complement
#print axioms cyp_budget
#print axioms cyp_nonneg
#print axioms cyp_far
#print axioms cyp_pair
#print axioms cyp_tail
#print axioms cyp_dyadic
#print axioms cyp_binary
#print axioms cyp_upper
#print axioms cyp_compare
#print axioms cyp_complete

end FiveSeedForest
