import ElderberryTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q : ℕ} {S L : Finset ℕ} {i a b : Bool}

def eldCoreList (i a b : Bool) : List ℕ :=
  (eldList i a).filter fun q => decide (b = true → q ≠ 31)

def eldCore (i a b : Bool) : Finset ℕ := (eldCoreList i a b).toFinset

theorem eld_gt (i a b : Bool) (h : q ∈ eldCore i a b) : 1 < q := by
  have all : ∀ p ∈ eldList i a, 1 < p := by cases i <;> cases a <;> decide +kernel
  exact all q (List.mem_filter.mp (List.mem_toFinset.mp h)).1

theorem eld_core (i a b : Bool) (qm : q ∈ clvV n S b)
    (hit : cwlKey a q ∈ eldZ i a) : cwlKey a q ∈ eldCore i a b := by
  refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hit,
    decide_eq_true_iff.mpr ?_⟩)
  intro on
  have ne : q ≠ 31 := fun eq => (mem_sdiff.mp qm).2 (by rw [eq, on]; decide)
  unfold cwlKey
  split
  · decide
  exact ne

/-- When p is missing, increase its price. If its slot is used by some
other terminal, that terminal pays at least the increased price. -/
theorem eld_listed (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (C : chrClosed n S (clvV n S b))
    (sub : L ⊆ arn_terminals (clvV n S b))
    (hit : ∀ q ∈ L, cwlKey a q ∈ eldZ i a)
    (miss : p ∉ arn_terminals (clvV n S b)) :
    (∏ x ∈ eldCore i a b, eldPrice a p x) ≤ ∏ q ∈ L, ctiY false q := by
  have inside (q : ℕ) (qm : q ∈ L) : q ∈ clvU n S := C.1 (mem_filter.mp (sub qm)).1
  have inj : Set.InjOn (cwlKey a) ↑L :=
    fun q qm r rm => cwl_inj D large ha (inside q qm) (inside r rm)
  have cover : L.image (cwlKey a) ⊆ eldCore i a b := by
    intro x xm
    obtain ⟨q,qm,rfl⟩ := mem_image.mp xm
    exact eld_core i a b (mem_filter.mp (sub qm)).1 (hit q qm)
  apply le_trans (prod_le_prod_of_subset_of_le_one cover
    (fun _ h => (eld_unit a p (eld_gt i a b h)).1.le)
    (fun _ h _ => (eld_unit a p (eld_gt i a b h)).2))
  rw [prod_image inj]
  apply prod_le_prod
  · intro q qm
    exact (eld_unit a p (eld_gt i a b (cover (mem_image_of_mem _ qm)))).1.le
  intro q qm
  exact eld_price D large ha C (sub qm) (fun e => miss (e ▸ sub qm))

def eldLower (i a b : Bool) : ℚ :=
  cinPair b * ((∏ x ∈ eldCore i a b, ctiY false x) * (1-2*eldR i a))

theorem eld_exchange (pm : p ∈ eldCore i a b) :
    eldCredit a p * (∏ x ∈ eldCore i a b, ctiY false x) =
      ctiY false p * (∏ x ∈ eldCore i a b, eldPrice a p x) := by
  let Z := eldCore i a b
  have rest : (∏ x ∈ Z.erase p, eldPrice a p x) = ∏ x ∈ Z.erase p, ctiY false x :=
    prod_congr rfl (fun x xm => if_neg (mem_erase.mp xm).1)
  rw [←mul_prod_erase Z (ctiY false) pm, ←mul_prod_erase Z (eldPrice a p) pm,
    rest, eldPrice, if_pos rfl, mul_left_comm]

theorem eld_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = crlLabels (if i then 41 else 53))
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (pm : p ∈ eldCore i a b) (miss : p ∉ arn_terminals (clvV n S b)) :
    eldCredit a p * eldLower i a b ≤ ctiY false p * elcU a := by
  obtain ⟨C, eq⟩ := eld_split D hb
  have mode := eld_mode D large e ha hb
  let T := arn_terminals (clvV n S b)
  let H := T.filter fun q => cwlKey a q ∈ eldZ i a
  let R := T.filter fun q => cwlKey a q ∉ eldZ i a
  have hs : H ⊆ T := filter_subset _ _
  have rs : R ⊆ T := filter_subset _ _
  have listed := eld_listed (i := i) D large ha C hs (fun _ h => (mem_filter.mp h).2) miss
  have rest := eld_tail D e mode C rs (fun _ h => (mem_filter.mp h).2)
  have split : (∏ q ∈ H, ctiY false q) * (∏ q ∈ R, ctiY false q) =
      ∏ q ∈ T, ctiY false q := prod_filter_mul_prod_filter_not T _ _
  have nn : 0 ≤ 1-2*eldR i a := by cases i <;> cases a <;> norm_num [eldR]
  have low := mul_le_mul listed rest nn
    ((prod_nonneg fun _ h => (eld_unit a p (eld_gt i a b h)).1.le).trans listed)
  rw [split] at low
  have one : ctiL false = 1 := by norm_num [ctiL, ctiNum]
  have weight : (∏ q ∈ T, ctiY false q) ≤ arnRatio (clvV n S b) := by
    simpa only [ctiFactor, one, one_pow, one_mul] using cti_weight false D C
  have high := eld_upper D large ha
  rw [eq] at high
  have step := (mul_le_mul_of_nonneg_left (low.trans weight)
    (by cases b <;> norm_num [cinPair] : 0 ≤ cinPair b)).trans high
  apply le_trans _ (mul_le_mul_of_nonneg_left step (cti_y_pos false (eld_gt i a b pm)).le)
  rw [eldLower, mul_left_comm (eldCredit a p), ←mul_assoc (eldCredit a p), eld_exchange pm,
    mul_assoc (ctiY false p), mul_left_comm (ctiY false p) (cinPair b)]

#print axioms eld_gt
#print axioms eld_core
#print axioms eld_listed
#print axioms eld_exchange
#print axioms eld_bound

end FiveSeedForest
