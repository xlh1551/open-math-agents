import CrownvetchCotoneaster

/-! ## Cowslip · Lists -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def cwlFlags : Finset ℕ := {37,43,67}

def cwlKey (a : Bool) (q : ℕ) : ℕ :=
  if a = true ∧ q ≠ 43 ∧ 11 ∣ q+1 then 373 else q

def cwlZ (S : Finset ℕ) (a : Bool) :=
  (ctoZ S).filter fun q => a = true → 11 ∣ q+1 → q = 43 ∨ q = 373

-- Round down to billionths, with value one off this short list.
def cwlData : List (ℕ × ℕ) := [
  (37, 960674082), (43, 977339899), (67, 985365015), (151, 993553592),
  (157, 990491653), (163, 993522307), (211, 993153697), (241, 995912236),
  (271, 994867574), (373, 997402926), (577, 997558307), (607, 997993417),
  (631, 998648161), (967, 998757686), (1087, 999542120), (1291, 999379751),
  (1801, 999521947), (2311, 999627492), (2887, 999884464), (3001, 999743792),
  (3361, 999779464), (3607, 999891880), (4027, 999858325), (4597, 999859426),
  (5323, 999966006)]

def cwlScale (q : ℕ) : ℕ :=
  min 1000000000 (max 1 ((cwlData.lookup q).getD 1000000000))

def cwlB (q : ℕ) : ℚ :=
  if 32768 < q+1 then 1 else (cwlScale q : ℚ)/1000000000

def cwlA (q : ℕ) : ℚ := min 1 (ctiY false q / cwlB q)

def cwlNum (S : Finset ℕ) (a : Bool) : ℕ :=
  if 41 ∈ S then (if a then 890564858 else 885572210) else (if a then 889879054 else 884985935)

def cwlBase (S : Finset ℕ) (a : Bool) : ℚ := (cwlNum S a:ℚ)/1000000000

theorem cwl_unit (q : ℕ) : 0 < cwlB q ∧ cwlB q ≤ 1 := by
  have hi : (cwlScale q : ℚ) ≤ 1000000000 := by
    exact_mod_cast (show cwlScale q ≤ 1000000000 from min_le_left _ _)
  have lo : 0 < cwlScale q := lt_min (by decide) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  unfold cwlB
  split
  · exact ⟨zero_lt_one, le_rfl⟩
  exact ⟨by positivity, (div_le_one (by norm_num)).mpr hi⟩

theorem cwl_default {q : ℕ} (h : 32768 < q+1) : cwlB q = 1 := if_pos h

theorem cwl_base_pos (S : Finset ℕ) (a : Bool) : 0 < cwlBase S a := by
  unfold cwlBase cwlNum
  split_ifs <;> norm_num

#print axioms cwl_unit
#print axioms cwl_default
#print axioms cwl_base_pos

end FiveSeedForest

/-! ## Cowslip · Base -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem cwl_prod (L : List ℕ) (nd : L.Nodup) (cap : ∀ p ∈ L, p+1 ≤ 32768) :
    (∏ p ∈ L.toFinset, cwlB p) = ((L.map cwlScale).prod : ℕ) / (1000000000:ℚ)^L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨ne, rest⟩ := List.nodup_cons.mp nd
    have miss : p ∉ L.toFinset := by simpa using ne
    rw [List.toFinset_cons, prod_insert miss, ih rest (fun q h => cap q (List.mem_cons_of_mem _ h)),
      cwlB, if_neg (cap p (List.mem_cons_self ..)).not_gt, List.map_cons, List.prod_cons,
      Nat.cast_mul, List.length_cons, pow_succ', div_mul_div_comm]

theorem cwl_baseline (_D : Data n S) (a : Bool) :
    cwlBase S a ≤ ∏ q ∈ cwlZ S a, cwlB q := by
  let L := (ctoSelect S).filter fun q => decide (a = true → 11 ∣ q+1 → q = 43 ∨ q = 373)
  have eq : cwlZ S a = L.toFinset := by
    ext q
    simp only [cwlZ, ctoZ, L, mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  have cert : L.Nodup ∧ (∀ p ∈ L, p+1 ≤ 32768) ∧
      cwlNum S a * 1000000000^L.length ≤ (L.map cwlScale).prod * 1000000000 := by
    unfold L ctoSelect cwlNum
    split <;> cases a <;> decide +kernel
  rw [eq, cwl_prod L cert.1 cert.2.1, cwlBase, div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast cert.2.2

#print axioms cwl_prod
#print axioms cwl_baseline

end FiveSeedForest

/-! ## Cowslip · Paid -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {S : Finset ℕ}

def cwlPower (q : ℕ) : ℕ :=
  if 256 ∣ q+1 then 8 else if 128 ∣ q+1 then 7 else citPower q

theorem cwl_test : ∀ q ∈ ctoList, q ≠ 7 ∧ 1 < q ∧ q+1 ≤ 32768 ∧ 2^cwlPower q ∣ q+1 ∧
    cwlScale q * 12999^cwlPower q * (q+1) + 13000^cwlPower q * (1000 * ctiScale true q) ≤
    13000^cwlPower q * (q*1000000000) := by
  decide +kernel

theorem cwl_paid {q : ℕ} (h : q ∈ ctoZ S) : cwlB q ≤ ctiFactor true q := by
  obtain ⟨_, lo, hi, dv, hit⟩ := cwl_test q (List.mem_toFinset.mp (cto_list S h))
  have le : cwlPower q ≤ branchCost q := (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp dv
  have cast : (cwlScale q : ℚ) * 12999^cwlPower q * (q+1) +
      13000^cwlPower q * (1000 * (ctiScale true q : ℚ)) ≤ 13000^cwlPower q * ((q:ℚ)*1000000000) := by
    exact_mod_cast hit
  rw [ctiFactor, cwlB, if_neg hi.not_gt]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (cti_rate true) le) (cti_y_pos true lo).le)
  rw [cti_lambda, div_pow, ctiY, ctiC]
  field_simp
  linarith only [cast]

#print axioms cwl_test
#print axioms cwl_paid

end FiveSeedForest

/-! ## Cowslip · Key -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r : ℕ} {S : Finset ℕ} {a : Bool}

/-- Any third distinct ordinary shift with a factor of 11 would force
the cube of 11 into 2n. One shift is known, the one at 43. -/
theorem cwl_unique (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (eq : n.factorization 11 = 2) (qm : q ∈ clvU n S) (rm : r ∈ clvU n S)
    (qn : q ≠ 43) (rn : r ≠ 43) (dq : 11 ∣ q+1) (dr : 11 ∣ r+1) : q = r := by
  by_contra ne
  have hit : 43 ∈ clvU n S := (mem_filter.mp (clv_first D large (q := 43) (by decide))).1
  have sub : ({q,r,43} : Finset ℕ) ⊆ n.primeFactors := by
    intro p pm
    have here : p ∈ clvU n S := by
      simp only [mem_insert, mem_singleton] at pm
      rcases pm with rfl|rfl|rfl
      · exact qm
      · exact rm
      exact hit
    exact (mem_filter.mp (mem_of_mem_erase here)).1
  have prod : (∏ p ∈ n.primeFactors, (1 + p^n.factorization p)) = 2*n :=
    prod_eq_two_mul D.perfect
  have div := prod_dvd_prod_of_subset _ _ (fun p : ℕ => 1+p^n.factorization p) sub
  rw [prod, prod_insert (by simp [ne, qn] : q ∉ ({r,43} : Finset ℕ)),
    prod_insert (by simp [rn] : r ∉ ({43} : Finset ℕ)), prod_singleton] at div
  have triple : 11^3 ∣ 2*n :=
    (mul_dvd_mul (arn_shifted_dvd D (mem_of_mem_erase qm) dq)
      (mul_dvd_mul (arn_shifted_dvd D (mem_of_mem_erase rm) dr)
        (arn_shifted_dvd D (mem_of_mem_erase hit) (by decide : 11 ∣ 43+1)))).trans div
  have pow := (show Nat.Coprime (11^3) 2 by decide).dvd_of_dvd_mul_left triple
  have lo := ((show Nat.Prime 11 by norm_num).pow_dvd_iff_le_factorization D.perfect.2.ne').mp pow
  omega

theorem cwl_hits (h : cwlKey a q = 373) : q ≠ 43 ∧ 11 ∣ q+1 := by
  unfold cwlKey at h
  split_ifs at h with test
  · exact test.2
  rw [h]
  decide

theorem cwl_inj (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) :
    Set.InjOn (cwlKey a) ↑(clvU n S) := by
  intro q qm r rm same
  by_cases on : a = true
  · by_cases h : cwlKey a q = 373
    · obtain ⟨qn, dq⟩ := cwl_hits h
      obtain ⟨rn, dr⟩ := cwl_hits (same.symm.trans h)
      exact cwl_unique D large (ha.mp on) qm rm qn rn dq dr
    have away (p : ℕ) (miss : cwlKey a p ≠ 373) : cwlKey a p = p := by
      unfold cwlKey at miss ⊢
      split_ifs at miss ⊢
      · exact (miss rfl).elim
      rfl
    exact (away q h).symm.trans (same.trans (away r (fun e => h (same.trans e))))
  simpa [cwlKey, on] using same

theorem cwl_flags (a : Bool) (h : q ∈ cwlFlags) : cwlKey a q = q := by
  simp only [cwlFlags, mem_insert, mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> cases a <;> decide

theorem cwl_skip (a : Bool) (h : q ∉ cwlFlags) : cwlKey a q ∉ cwlFlags := by
  unfold cwlKey
  split
  · decide
  exact h

theorem cwl_hit (D : Data n S) (a : Bool) (h : cisEligible S q) :
    cwlKey a q ∈ cwlZ S a ∨ 32768 < cwlKey a q+1 := by
  unfold cwlKey
  split_ifs with test
  · have mem : 373 ∈ ctoZ S := by unfold ctoZ ctoSelect; split <;> decide +kernel
    exact Or.inl (mem_filter.mpr ⟨mem, fun _ _ => Or.inr rfl⟩)
  rcases cto_hit D h with mem|big
  · exact Or.inl (mem_filter.mpr ⟨mem, fun on dv => Or.inl (by
      by_contra ne
      exact test ⟨on, ne, dv⟩)⟩)
  exact Or.inr big

#print axioms cwl_unique
#print axioms cwl_hits
#print axioms cwl_inj
#print axioms cwl_flags
#print axioms cwl_skip
#print axioms cwl_hit

end FiveSeedForest

/-! ## Cowslip · Surrogate -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L : Finset ℕ} {a b : Bool}

theorem cwl_small : ∀ q ∈ ctoList, q ≠ 43 → 11 ∣ q+1 → ¬11^2 ∣ q+1 →
    ctiY false 373 ≤ ctiY false q ∧ cwlB 373 ≤ cwlB q := by
  decide +kernel

theorem cwl_far (hi : 32768 < q+1) : 1-2*((1:ℚ)/32768) ≤ ctiY false q := by
  have le : (32768:ℚ) ≤ q+1 := by exact_mod_cast hi.le
  apply le_trans _ (cti_loss false q)
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<32768) le]

/-- When the exponent at 11 is two, replace a possible second occurrence
by 373 in both estimates. No assertion of membership of 373 is needed. -/
theorem cwl_surrogate (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (qm : q ∈ clvU n S) (h : cisEligible S q) :
    ctiY false (cwlKey a q) ≤ ctiY false q ∧ cwlB (cwlKey a q) ≤ cwlB q := by
  unfold cwlKey
  split_ifs with test
  · obtain ⟨on, ne, dv⟩ := test
    rcases cto_hit D h with mem|big
    · exact cwl_small _ (List.mem_toFinset.mp (cto_list S mem)) ne dv
        (clv_eleven D large (ha.mp on) qm ne)
    rw [cwl_default big]
    exact ⟨(by decide +kernel : ctiY false 373 ≤ 1-2*((1:ℚ)/32768)).trans
      (cwl_far big), (cwl_unit _).2⟩
  exact ⟨le_rfl, le_rfl⟩

theorem cwl_pos (a : Bool) (h : 1 < q) : 0 < ctiY false (cwlKey a q) := by
  apply cti_y_pos
  unfold cwlKey
  split
  · decide
  exact h

theorem cwl_a_pos (a : Bool) (h : 1 < q) : 0 < cwlA (cwlKey a q) :=
  lt_min zero_lt_one (div_pos (cwl_pos a h) (cwl_unit _).1)

theorem cwl_left (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (h : q ∈ cedPaid n S) :
    ctiY false (cwlKey a q) ≤ ctiY false q :=
  (cwl_surrogate D large ha (ced_anchor n S (ctr_member h)) (cis_left D h)).1

theorem cwl_binary (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (h : q ∈ cedPaid n S) :
    cwlB (cwlKey a q) * cwlA (cwlKey a q) ≤ ctiY false q := by
  apply le_trans _ (cwl_left D large ha h)
  rw [mul_comm]
  exact (le_div_iff₀ (cwl_unit _).1).mp (min_le_right _ _)

theorem cwl_outside (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) (h : q ∈ ctoPaid n S b L) :
    cwlB (cwlKey a q) ≤ ctiFactor true q := by
  have el := cto_right D hb roots h
  have qm := csm_sub D b L (mem_filter.mp (mem_filter.mp h).1).1
  apply le_trans (cwl_surrogate D large ha qm el).2
  rcases cto_hit D el with mem|big
  · exact cwl_paid mem
  rw [cwl_default big]
  exact cti_tail el.2.1 (by omega)

#print axioms cwl_small
#print axioms cwl_far
#print axioms cwl_surrogate
#print axioms cwl_pos
#print axioms cwl_a_pos
#print axioms cwl_left
#print axioms cwl_binary
#print axioms cwl_outside

end FiveSeedForest

/-! ## Cowslip · Joint -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S L V : Finset ℕ} {a b : Bool}

/-- For the binary part of the baseline one can use any subset V.
The two uses are the entire paid set and the selected flags. -/
theorem cwl_joint (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) (sub : V ⊆ cedPaid n S) :
    cwlBase S a ≤ (∏ q ∈ V, cwlB (cwlKey a q)) *
      (∏ q ∈ ctoPaid n S b L, ctiFactor true q) := by
  let U := V ∪ ctoPaid n S b L
  let Z := U.image (cwlKey a)
  have dis : Disjoint V (ctoPaid n S b L) := (cto_paid_disjoint n S b L).mono_left sub
  have ordinary (q : ℕ) (h : q ∈ U) : q ∈ clvU n S := by
    rcases mem_union.mp h with left|right
    · exact ced_anchor n S (ctr_member (sub left))
    exact csm_sub D b L (mem_filter.mp (mem_filter.mp right).1).1
  have inj : Set.InjOn (cwlKey a) ↑U := fun q qm r rm =>
    cwl_inj D large ha (ordinary q qm) (ordinary r rm)
  have eligible (q : ℕ) (h : q ∈ U) : cisEligible S q := by
    rcases mem_union.mp h with left|right
    · exact cis_left D (sub left)
    exact cto_right D hb roots right
  calc
    _ ≤ ∏ q ∈ cwlZ S a, cwlB q := cwl_baseline D a
    _ = ∏ q ∈ cwlZ S a ∪ Z, cwlB q := by
      apply prod_subset subset_union_left
      intro q qm miss
      obtain ⟨p, pm, rfl⟩ := mem_image.mp ((mem_union.mp qm).resolve_left miss)
      exact cwl_default ((cwl_hit D a (eligible p pm)).resolve_left miss)
    _ ≤ ∏ q ∈ Z, cwlB q :=
      prod_le_prod_of_subset_of_le_one subset_union_right
        (fun q _ => (cwl_unit q).1.le) (fun q _ _ => (cwl_unit q).2)
    _ = ∏ q ∈ U, cwlB (cwlKey a q) := prod_image inj
    _ ≤ _ := by
      unfold U
      rw [prod_union dis]
      exact mul_le_mul_of_nonneg_left
        (prod_le_prod (fun _ _ => (cwl_unit _).1.le)
          (fun _ h => cwl_outside D large ha hb roots h))
        (prod_nonneg fun _ _ => (cwl_unit _).1.le)

theorem cwl_cost (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) :
    cwlBase S a * (∏ q ∈ cedPaid n S, cwlA (cwlKey a q)) ≤
      (∏ q ∈ cedPaid n S, ctiY false q) * (∏ q ∈ ctoPaid n S b L, ctiFactor true q) := by
  have pos : 0 ≤ ∏ q ∈ cedPaid n S, cwlA (cwlKey a q) :=
    prod_nonneg fun _ h => (cwl_a_pos a (cis_left D h).1.one_lt).le
  apply le_trans (mul_le_mul_of_nonneg_right (cwl_joint D large ha hb roots Subset.rfl) pos)
  rw [mul_right_comm, ←prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun q h => mul_nonneg (cwl_unit _).1.le
      (cwl_a_pos a (cis_left D h).1.one_lt).le) (fun _ h => cwl_binary D large ha h))
    (prod_nonneg fun _ h => (cti_factor_pos true (cto_right D hb roots h).1.one_lt).le)

theorem cwl_flag (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) (sub : V ⊆ cedPaid n S) (flags : V ⊆ cwlFlags)
    (free : 1 ≤ ∏ q ∈ ctoFree n S b L, ctiFactor true q) :
    cwlBase S a ≤ (∏ q ∈ V, cwlB q) *
      (∏ q ∈ arn_terminals (csmW n S b L), ctiFactor true q) := by
  have step := cwl_joint D large ha hb roots sub
  have eq : (∏ q ∈ V, cwlB (cwlKey a q)) = ∏ q ∈ V, cwlB q :=
    prod_congr rfl fun _ h => congrArg cwlB (cwl_flags a (flags h))
  rw [eq] at step
  have bound := le_mul_of_one_le_right ((cwl_base_pos S a).le.trans step) free
  apply step.trans
  apply le_trans bound
  rw [mul_assoc]
  unfold ctoFree ctoPaid
  rw [prod_filter_mul_prod_filter_not]

#print axioms cwl_joint
#print axioms cwl_cost
#print axioms cwl_flag

end FiveSeedForest

/-! ## Cowslip · Complete -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S L E : Finset ℕ} {a b : Bool}

def cwlFixed (S : Finset ℕ) (a b : Bool) : ℚ :=
  ctiL true ^ csmD b * (csmTail * cinPair b * cwlBase S a)

def cwlBound (m : ℕ) (a : Bool) : ℚ := ctiL true ^ m * csmU a

theorem cwl_nonneg (S : Finset ℕ) (a b : Bool) : 0 ≤ cwlFixed S a b :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (cti_rate true)) _)
    (mul_nonneg (csm_nonneg b) (cwl_base_pos S a).le)

/-- Estimate the actual binary ratio from its paid terminal factors. -/
theorem cwl_y (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 9)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    ctoFloor b * (∏ q ∈ cedPaid n S, ctiY false (cwlKey a q)) ≤
      csmRatio m (aubOdd S T) * (1+1/2^30) := by
  intro T m
  apply le_trans _ ((cti_binary D).trans (csm_binary D cost).2)
  rw [mul_comm]
  have bound := cto_binary D hb roots
  have left : (∏ q ∈ cedPaid n S, ctiY false (cwlKey a q)) ≤
      ∏ q ∈ cedPaid n S, ctiY false q :=
    prod_le_prod (fun _ h => (cwl_pos a (cis_left D h).1.one_lt).le)
      (fun _ h => cwl_left D large ha h)
  apply le_trans (mul_le_mul left bound (cto_floor_pos b).le
    (prod_nonneg fun _ h => (cti_y_pos false (cis_left D h).1.one_lt).le))
  unfold cedFree cedPaid
  rw [prod_filter_mul_prod_filter_not]

/-- The binary ratio also bounds the room left for outside paid terminals.
The baseline is charged only against the chosen binary flags and the outside. -/
theorem cwl_r (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 9)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) (sub : E ⊆ cedPaid n S) (flags : E ⊆ cwlFlags)
    (free : 1 ≤ ∏ q ∈ ctoFree n S b L, ctiFactor true q) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    cwlFixed S a b * csmRatio m (aubOdd S T) ≤ cwlBound m a * (∏ q ∈ E, cwlB q) := by
  intro T m
  let r := csmRatio m (aubOdd S T)
  let P := arnRatio (anchorForest n S)
  let Z := ∏ q ∈ arn_terminals (csmW n S b L), ctiFactor true q
  let B := ∏ q ∈ E, cwlB q
  let G := ctiL true ^ csmD b * (csmTail * cinPair b)
  have base : cwlBase S a ≤ B * Z := cwl_flag D large ha hb roots sub flags free
  have rp : 0 ≤ r := by unfold r csmRatio; positivity
  have gp : 0 ≤ G := mul_nonneg (pow_nonneg (zero_le_one.trans (cti_rate true)) _)
    (csm_nonneg b)
  have bp : 0 ≤ B := prod_nonneg fun _ _ => (cwl_unit _).1.le
  have bound : G * (P * Z) ≤ cwlBound m a := by
    unfold G
    rw [mul_assoc]
    apply csm_complete D large cost ha hb roots (cti_rate true)
    rw [mul_left_comm (ctiL true ^ _)]
    exact mul_le_mul_of_nonneg_left (cti_weight true D (csm_closed D hb roots))
      (prod_nonneg fun _ _ => by positivity)
  calc
    cwlFixed S a b * r = G * (cwlBase S a * r) := by unfold cwlFixed G; ring
    _ ≤ G * ((B * Z) * P) := mul_le_mul_of_nonneg_left
      (mul_le_mul base (csm_binary D cost).1 rp ((cwl_base_pos S a).le.trans base)) gp
    _ = G * (P * Z) * B := by ring
    _ ≤ cwlBound m a * B := mul_le_mul_of_nonneg_right bound bp

/-- Use this with the common free bound or the one improved by 2001/2000.
The only remaining binary factors are the relabelled A values. -/
theorem cwl_complete {u : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 9)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) (nn : 0 ≤ u)
    (free : u ≤ (∏ q ∈ cedFree n S, ctiY false q) *
      (∏ q ∈ ctoFree n S b L, ctiFactor true q)) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cwlFixed S a b * u * (∏ q ∈ cedPaid n S, cwlA (cwlKey a q)) ≤ cwlBound m a := by
  intro m
  have step := cwl_cost D large ha hb roots
  have first := mul_le_mul step free nn
    ((mul_nonneg (cwl_base_pos S a).le
      (prod_nonneg fun _ h => (cwl_a_pos a (cis_left D h).1.one_lt).le)).trans step)
  rw [mul_mul_mul_comm (∏ q ∈ cedPaid n S, ctiY false q)] at first
  unfold cedPaid cedFree ctoPaid ctoFree at first
  rw [prod_filter_mul_prod_filter_not, prod_filter_mul_prod_filter_not] at first
  apply le_trans _ (cti_compare D large cost ha hb roots)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left first (csm_nonneg b))
    (pow_nonneg (zero_le_one.trans (cti_rate true)) (csmD b)))
  unfold cwlFixed cedPaid
  exact le_of_eq (by ring)

#print axioms cwl_nonneg
#print axioms cwl_y
#print axioms cwl_r
#print axioms cwl_complete

end FiveSeedForest
