import CrownvetchCrassula

/-! ## Crocosmia · Counts -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q s : ℕ} {S V : Finset ℕ} {a : Bool}

theorem crc_three (a : Bool) (q s : ℕ) : cruMult a q s ≤ 3 := by
  unfold cruMult
  split_ifs <;> decide

theorem crc_same (miss : ¬(a = true ∧ cwlKey a q = 373)) : cwlKey a q = q := by
  unfold cwlKey at miss ⊢
  split_ifs at miss ⊢ with test
  · exact (miss ⟨test.1, rfl⟩).elim
  rfl

/-- The occurrences assigned to a renamed terminal are all paid by
divisibility of its original shift. The surrogate needs only one 11. -/
theorem crc_power (a : Bool) (q s : ℕ) : s^cruMult a (cwlKey a q) s ∣ q+1 := by
  rw [cruMult]
  by_cases low : a = true ∧ cwlKey a q = 373
  · rw [if_pos low]
    split_ifs with eq
    · rw [pow_one, eq]
      exact (cwl_hits low.2).2
    simp
  rw [if_neg low, crc_same low]
  split_ifs with cube square once
  · exact cube
  · exact square
  · rwa [pow_one]
  simp

theorem crc_has (D : Data n S) (a : Bool) (h : q ∈ cedPaid n S) :
    ∃ s ∈ S, 1 ≤ cruMult a (cwlKey a q) s := by
  by_cases low : a = true ∧ cwlKey a q = 373
  · have sm : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
    exact ⟨11, sm, by rw [cruMult, if_pos low, if_pos rfl]⟩
  obtain ⟨s, sm, dv⟩ := (mem_filter.mp h).2
  refine ⟨s, sm, ?_⟩
  rw [cruMult, if_neg low, crc_same low]
  split_ifs <;> decide

theorem crc_count (D : Data n S) (a : Bool) (sm : s ∈ S) (sub : V ⊆ cedPaid n S) :
    (∑ q ∈ V, cruMult a (cwlKey a q) s) ≤ charge (sourceForest n S 2) s := by
  let T := sourceForest n S 2
  have cover : V ⊆ T := fun _ h => mem_of_mem_erase (ctr_member (sub h))
  have shifts : s^(∑ q ∈ V, cruMult a (cwlKey a q) s) ∣ ∏ q ∈ V, (q+1) := by
    rw [←prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ (fun q _ => crc_power a q s)
  have dv := shifts.trans (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) cover)
  have nz : shiftProduct T ≠ 0 := (prod_pos fun q (_ : q ∈ T) => Nat.succ_pos q).ne'
  exact (((D.repeated s).mp sm).1.pow_dvd_iff_le_factorization nz).mp dv

#print axioms crc_three
#print axioms crc_same
#print axioms crc_power
#print axioms crc_has
#print axioms crc_count

end FiveSeedForest

/-! ## Crocosmia · Codes -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s i j : ℕ} {S V : Finset ℕ} {a : Bool}

def crcPairs (V : Finset ℕ) (a : Bool) (s : ℕ) : Finset (Σ _q : ℕ, ℕ) :=
  V.sigma (fun q => range (cruMult a (cwlKey a q) s))

def crcCode (a : Bool) (p : Σ _q : ℕ, ℕ) := 3*cwlKey a p.1 + p.2

/-- For a fixed label there are at most three occurrences at a terminal.
The starting values of the codes are distinct multiples of three. -/
theorem crc_inj (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (sub : V ⊆ cedPaid n S) (s : ℕ) :
    Set.InjOn (crcCode a) ↑(crcPairs V a s) := by
  rintro ⟨q, k⟩ hk ⟨r, l⟩ hl eq
  have left : q ∈ V ∧ k < cruMult a (cwlKey a q) s := by
    simpa only [Finset.mem_coe, crcPairs, mem_sigma, mem_range] using hk
  have right : r ∈ V ∧ l < cruMult a (cwlKey a r) s := by
    simpa only [Finset.mem_coe, crcPairs, mem_sigma, mem_range] using hl
  have kl : k < 3 := left.2.trans_le (crc_three _ _ _)
  have ll : l < 3 := right.2.trans_le (crc_three _ _ _)
  change 3*cwlKey a q+k = 3*cwlKey a r+l at eq
  have same : cwlKey a q = cwlKey a r := by omega
  have qr : q = r := cwl_inj D large ha (ced_anchor n S (ctr_member (sub left.1)))
    (ced_anchor n S (ctr_member (sub right.1))) same
  have ij : k = l := by omega
  rw [qr, ij]

theorem crc_card (V : Finset ℕ) (a : Bool) (s : ℕ) :
    (crcPairs V a s).card = ∑ q ∈ V, cruMult a (cwlKey a q) s := by
  simp only [crcPairs, card_sigma, card_range]

theorem crc_group (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hi : i ≤ 2) (sm : s ∈ S)
    (sub : V ⊆ cedPaid n S) (budget : (∑ q ∈ V, cruMult a (cwlKey a q) s) ≤ j) :
    cruFactor S a i s j ≤
      ∏ q ∈ V, ∏ k ∈ range (cruMult a (cwlKey a q) s), cruPrice S a i s (3*cwlKey a q+k) := by
  let U := crcPairs V a s
  have inj := crc_inj D large ha sub s
  have good := cru_table D a hi sm
  have bound : (U.image (crcCode a)).card ≤ j := by
    rw [card_image_of_injOn inj, crc_card]
    exact budget
  apply le_trans (cft_anti good bound)
  have pay := cft_product (L := U.image (crcCode a)) (A := cruPrice S a i s)
    good (fun _ _ => le_rfl)
  rw [prod_image inj] at pay
  unfold U crcPairs at pay
  rw [prod_sigma] at pay
  exact pay

#print axioms crc_inj
#print axioms crc_card
#print axioms crc_group

end FiveSeedForest

/-! ## Crocosmia · Price -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q s i : ℕ} {S : Finset ℕ} {a : Bool}

theorem crc_pos {d : List (ℕ × ℚ)} (good : cftGood cruLater d = true) (k : ℕ) :
    0 < cftPrice cruLater d k := by
  induction d with
  | nil =>
    rw [cftGood, decide_eq_true_eq] at good
    exact good.1
  | cons x d ih =>
    rw [cftPrice]
    split
    · exact (cft_cons good).1.1
    exact ih (cft_cons good).2

theorem crc_unit (D : Data n S) (a : Bool) (hi : i ≤ 2) (sm : s ∈ S) (k : ℕ) :
    0 ≤ cruPrice S a i s k ∧ cruPrice S a i s k ≤ 1 := by
  have good := cru_table D a hi sm
  exact ⟨(crc_pos good k).le, (cft_le good k).trans (cft_bounds good).2.2⟩

theorem crc_one {α : Type*} {F : α → ℚ} {V : Finset α} {x : α}
    (unit : ∀ p ∈ V, 0 ≤ F p ∧ F p ≤ 1) (hit : x ∈ V) : (∏ p ∈ V, F p) ≤ F x := by
  simpa only [prod_singleton] using
    (prod_le_prod_of_subset_of_le_one (f := F) (singleton_subset_iff.mpr hit)
      (fun p m => (unit p m).1) (fun p m _ => (unit p m).2))

/-- Beyond the table the bound at any one occurrence is sufficient.
The remaining prices are at most one and nonnegative. -/
theorem crc_late (D : Data n S) (a : Bool) (hi : i ≤ 2) (h : q ∈ cedPaid n S) :
    (∏ s ∈ S, ∏ j ∈ range (cruMult a (cwlKey a q) s),
      cruPrice S a i s (3*cwlKey a q+j)) ≤ cruLater := by
  let p := cwlKey a q
  let F := fun s => ∏ j ∈ range (cruMult a p s), cruPrice S a i s (3*p+j)
  obtain ⟨s, sm, many⟩ := crc_has D a h
  have unit (t : ℕ) (tm : t ∈ S) : 0 ≤ F t ∧ F t ≤ 1 := by
    have nn (j : ℕ) (_ : j ∈ range (cruMult a p t)) : 0 ≤ cruPrice S a i t (3*p+j) :=
      (crc_unit D a hi tm _).1
    exact ⟨prod_nonneg nn, prod_le_one nn (fun _ _ => (crc_unit D a hi tm _).2)⟩
  have hit : 0 ∈ range (cruMult a p s) := mem_range.mpr many
  exact (crc_one unit sm).trans ((crc_one (F := fun j => cruPrice S a i s (3*p+j))
    (fun _ _ => crc_unit D a hi sm _) hit).trans (cft_le (cru_table D a hi sm) _))

theorem crc_entry (D : Data n S) (a : Bool) (hi : i ≤ 2) (h : q ∈ cedPaid n S)
    (rest : i = 0 ∨ q ∉ cwlFlags) :
    (∏ s ∈ S, ∏ j ∈ range (cruMult a (cwlKey a q) s),
      cruPrice S a i s (3*cwlKey a q+j)) ≤ cruValue i (cwlKey a q) := by
  rcases cwl_hit D a (cis_left D h) with mem|big
  · exact cru_check D hi mem (rest.imp_right (cwl_skip a))
  apply (crc_late D a hi h).trans
  have le := cru_tail.trans (cwl_far big)
  rw [cruValue]
  split
  · exact le
  rw [cwlA, cwl_default big, div_one]
  exact le_min (cru_tail.trans (by norm_num)) le

#print axioms crc_pos
#print axioms crc_unit
#print axioms crc_one
#print axioms crc_late
#print axioms crc_entry

end FiveSeedForest

/-! ## Crocosmia · Weight -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n i : ℕ} {S V : Finset ℕ} {a : Bool}

def crcWeight (S : Finset ℕ) (a : Bool) (i : ℕ) (h : ℕ → ℕ) : ℚ :=
  ∏ s ∈ S, cruFactor S a i s (h s)

/-- Regroup the witness prices by terminal. Each label uses at most its
available budget. The set V can be reduced after selecting the flags. -/
theorem crc_weight (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hi : i ≤ 2) (h : ℕ → ℕ)
    (sub : V ⊆ cedPaid n S) (rest : ∀ q ∈ V, i = 0 ∨ q ∉ cwlFlags)
    (budget : ∀ s ∈ S, (∑ q ∈ V, cruMult a (cwlKey a q) s) ≤ h s) :
    crcWeight S a i h ≤ ∏ q ∈ V, cruValue i (cwlKey a q) := by
  let F := fun s q => ∏ k ∈ range (cruMult a (cwlKey a q) s), cruPrice S a i s (3*cwlKey a q+k)
  have by_label (s : ℕ) (sm : s ∈ S) : cruFactor S a i s (h s) ≤ ∏ q ∈ V, F s q :=
    crc_group D large ha hi sm sub (budget s sm)
  have by_terminal (q : ℕ) (qm : q ∈ V) : (∏ s ∈ S, F s q) ≤ cruValue i (cwlKey a q) :=
    crc_entry D a hi (sub qm) (rest q qm)
  calc
    _ ≤ ∏ s ∈ S, ∏ q ∈ V, F s q :=
      prod_le_prod (fun _ sm => (cft_pos (cru_table D a hi sm) _).le) by_label
    _ = ∏ q ∈ V, ∏ s ∈ S, F s q := prod_comm
    _ ≤ _ := prod_le_prod (fun _ _ => prod_nonneg fun _ sm =>
      prod_nonneg fun _ _ => (crc_unit D a hi sm _).1) by_terminal

theorem crc_full (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) :
    crcWeight S a 0 (fun s => charge (sourceForest n S 2) s) ≤
      ∏ q ∈ cedPaid n S, cwlA (cwlKey a q) :=
  crc_weight D large ha (by decide : 0 ≤ 2) _ Subset.rfl (fun _ _ => Or.inl rfl)
    (fun _ sm => crc_count D a sm Subset.rfl)

#print axioms crc_weight
#print axioms crc_full

end FiveSeedForest

/-! ## Crocosmia · Flags -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q i s : ℕ} {S E : Finset ℕ} {a : Bool}

/-- For 37, 43 and 67 this gives one occurrence at 19, 11 and 17
respectively, independently of the exponent class at 11. -/
def crcDebit (E : Finset ℕ) (s : ℕ) := ∑ q ∈ E, cruMult false q s

theorem crc_flag (a : Bool) (s : ℕ) (h : q ∈ cwlFlags) :
    cruMult a (cwlKey a q) s = cruMult false q s := by
  have ne : q ≠ 373 := fun e => (by decide : 373 ∉ cwlFlags) (e ▸ h)
  rw [cwl_flags a h]
  simp [cruMult, ne]

theorem crc_debit (D : Data n S) (a : Bool) (sub : E ⊆ cedPaid n S)
    (flags : E ⊆ cwlFlags) (sm : s ∈ S) :
    (∑ q ∈ cedPaid n S \ E, cruMult a (cwlKey a q) s) + crcDebit E s ≤
      charge (sourceForest n S 2) s := by
  have eq : (∑ q ∈ E, cruMult a (cwlKey a q) s) = crcDebit E s :=
    sum_congr rfl fun _ qm => crc_flag a s (flags qm)
  rw [←eq, sum_sdiff sub]
  exact crc_count D a sm Subset.rfl

theorem crc_rest (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hi : i ≤ 2)
    (eq : E = cedPaid n S ∩ cwlFlags) :
    (∏ q ∈ E, cruValue i q) *
      crcWeight S a i (fun s => charge (sourceForest n S 2) s - crcDebit E s) ≤
      ∏ q ∈ cedPaid n S, cruValue i (cwlKey a q) := by
  have sub : E ⊆ cedPaid n S := by rw [eq]; exact inter_subset_left
  have flags : E ⊆ cwlFlags := by rw [eq]; exact inter_subset_right
  have rest (q : ℕ) (qm : q ∈ cedPaid n S \ E) : i = 0 ∨ q ∉ cwlFlags := by
    obtain ⟨mem, out⟩ := mem_sdiff.mp qm
    rw [eq] at out
    exact Or.inr (fun h => out (mem_inter.mpr ⟨mem, h⟩))
  let g := fun s => charge (sourceForest n S 2) s - crcDebit E s
  have budget (s : ℕ) (sm : s ∈ S) :
      (∑ q ∈ cedPaid n S \ E, cruMult a (cwlKey a q) s) ≤ g s := by
    have le := crc_debit D a sub flags sm
    unfold g
    omega
  have pos : 0 ≤ ∏ q ∈ E, cruValue i q := by
    apply prod_nonneg
    intro q qm
    have lo := (cis_left D (sub qm)).1.one_lt
    rw [← cwl_flags a (flags qm), cruValue]
    split
    · exact (cwl_pos a lo).le
    exact (cwl_a_pos a lo).le
  have val : (∏ q ∈ E, cruValue i (cwlKey a q)) = ∏ q ∈ E, cruValue i q :=
    prod_congr rfl fun _ qm => congrArg (cruValue i) (cwl_flags a (flags qm))
  apply le_trans (mul_le_mul_of_nonneg_left
    (crc_weight D large ha hi g sdiff_subset rest budget) pos)
  rw [←val, mul_comm, prod_sdiff sub]

#print axioms crc_flag
#print axioms crc_debit
#print axioms crc_rest

end FiveSeedForest

/-! ## Crocosmia · Complete -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

/-- First use all binary prices. Unless the free product supplies the
bonus, the three additional tests use the exact selected flag subset E. -/
abbrev crcTests (S : Finset ℕ) (a b : Bool) (m M : ℕ) (h : ℕ → ℕ)
    (E : Finset ℕ) : Prop :=
  let G := cwlFixed S a b
  let U := cwlBound m a
  let r := csmRatio m M
  let g := fun s => h s - crcDebit E s
  G * ctoFloor b * crcWeight S a 0 h ≤ U ∧
    (G * (ctoBoost * ctoFloor b) * crcWeight S a 0 h ≤ U ∨
      ((∀ s ∈ S, crcDebit E s ≤ h s) ∧
       G * ctoFloor b * ((∏ q ∈ E, cwlA q) * crcWeight S a 1 g) ≤ U ∧
       G * r ≤ U * (∏ q ∈ E, cwlB q) ∧
       ctoFloor b * ((∏ q ∈ E, ctiY false q) * crcWeight S a 2 g) ≤ r * (1+1/2^30)))

variable {n : ℕ} {S L : Finset ℕ} {a b : Bool}

theorem crc_first {u : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 9)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) (nn : 0 ≤ u)
    (free : u ≤ (∏ q ∈ cedFree n S, ctiY false q) *
      (∏ q ∈ ctoFree n S b L, ctiFactor true q)) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    cwlFixed S a b * u * crcWeight S a 0 (fun s => charge T s) ≤ cwlBound m a :=
  (mul_le_mul_of_nonneg_left (crc_full D large ha)
    (mul_nonneg (cwl_nonneg S a b) nn)).trans (cwl_complete D large cost ha hb roots nn free)

theorem crc_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 9)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    ∃ E, E ⊆ cwlFlags ∧ crcTests S a b m (aubOdd S T) (fun s => charge T s) E := by
  intro T m
  obtain ⟨L, roots⟩ := csm_select D large cost hb
  let E := cedPaid n S ∩ cwlFlags
  have sub : E ⊆ cedPaid n S := inter_subset_left
  have flags : E ⊆ cwlFlags := inter_subset_right
  have nn := (cto_floor_pos b).le
  have plain := cto_plain D hb roots
  refine ⟨E, flags, crc_first D large cost ha hb roots nn plain, ?_⟩
  rcases cto_complete D hb roots with bonus|free
  · exact Or.inl (crc_first D large cost ha hb roots
      (mul_nonneg (by norm_num [ctoBoost]) nn) bonus)
  right
  refine ⟨?_, ?_, cwl_r D large cost ha hb roots sub flags free, ?_⟩
  · intro s sm
    exact (Nat.le_add_left _ _).trans (crc_debit D a sub flags sm)
  · have rest := crc_rest (E := E) D large ha (by decide : 1 ≤ 2) rfl
    exact (mul_le_mul_of_nonneg_left rest (mul_nonneg (cwl_nonneg S a b) nn)).trans
      (cwl_complete D large cost ha hb roots nn plain)
  have rest := crc_rest (E := E) D large ha (by decide : 2 ≤ 2) rfl
  exact (mul_le_mul_of_nonneg_left rest nn).trans (cwl_y D large cost ha hb roots)

#print axioms crc_first
#print axioms crc_complete

end FiveSeedForest
