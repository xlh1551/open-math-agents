import EmiliaEuler
import EmiliaRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S W L : Finset ℕ}

def emiR : ℚ := 2776/10000000

/-- Compare the excluded shifts with the image of the remaining terminals. -/
theorem emi_remainder (D : Data n S) (e : S = crlLabels 53)
    (C : chrClosed n S W) (sub : L ⊆ arn_terminals W)
    (miss : ∀ q ∈ L, q ∉ eldZ false false) :
    (∑ q ∈ L, (1:ℚ)/(q+1)) ≤ emiR := by
  obtain ⟨E, good, high⟩ := emi_excess
  let X := L.image (fun q => q+1)
  have dis : Disjoint E X := by
    apply disjoint_left.mpr
    intro y ym h
    obtain ⟨q, qm, rfl⟩ := mem_image.mp h
    obtain ⟨pr, res⟩ := ced_spec D (C.1 (mem_filter.mp (sub qm)).1)
    have lo := pr.one_lt
    exact (good _ ym).2.2.2.2 (good _ ym).1 (by omega)
      (by simpa using miss q qm) (by simpa using pr)
  have ok : ∀ y ∈ E ∪ X, 0 < y ∧ y % 6 = 2 ∧
      y.primeFactors ⊆ insert 2 (eldA false false) := by
    intro y ym
    rcases mem_union.mp ym with ey|xy
    · exact ⟨(good y ey).2.1, (good y ey).1, (good y ey).2.2.2.1⟩
    obtain ⟨q, qm, rfl⟩ := mem_image.mp xy
    have res := (ced_spec D (C.1 (mem_filter.mp (sub qm)).1)).2
    have supp := chr_support D C (sub qm)
    rw [e] at supp
    exact ⟨Nat.succ_pos q, by omega, supp⟩
  have harm := emi_euler (E ∪ X) ok
  have inj : Function.Injective (fun q : ℕ => q+1) := fun _ _ eq => Nat.add_right_cancel eq
  rw [sum_union dis] at harm
  unfold X at harm
  rw [sum_image inj.injOn] at harm
  simp only [Nat.cast_add, Nat.cast_one] at harm
  exact (le_sub_iff_add_le'.mpr harm).trans high

theorem emi_tail (D : Data n S) (e : S = crlLabels 53)
    (C : chrClosed n S W) (sub : L ⊆ arn_terminals W)
    (miss : ∀ q ∈ L, q ∉ eldZ false false) :
    1-2*emiR ≤ ∏ q ∈ L, ctiY false q := by
  have hit := emi_remainder D e C sub miss
  apply le_trans _ (cto_deficit (fun _ h => (ced_spec D (C.1 (mem_filter.mp (sub h)).1)).1.one_lt))
  linarith only [hit]

/-- True denotes the case where 31 and 61 were removed and priced separately. -/
def emiTarget (b : Bool) : ℕ := if b then 1801 else 373

def emiList (b : Bool) : List ℕ :=
  (eldList false false).filter fun q => decide (q ≠ emiTarget b ∧ (b = true → q ≠ 31))

def emiKeys (b : Bool) : Finset ℕ := (emiList b).toFinset

theorem emi_gap (b : Bool) :
    elcU false < cinPair b * ((∏ p ∈ emiKeys b, ctiY false p) * (1-2*emiR)) := by
  have nd : (emiList b).Nodup := by cases b <;> decide +kernel
  rw [emiKeys, List.prod_toFinset _ nd]
  cases b <;> decide +kernel

/-- The only comparison input is the upper bound after extracting the pair. -/
theorem emi_forced (D : Data n S) (e : S = crlLabels 53) (b : Bool)
    (C : chrClosed n S W) (drop : b = true → 31 ∉ W)
    (upper : cinPair b * arnRatio W ≤ elcU false) :
    emiTarget b ∈ arn_terminals W := by
  by_contra absent
  let T := arn_terminals W
  let H := T.filter fun q => q ∈ eldZ false false
  let R := T.filter fun q => q ∉ eldZ false false
  have hs : H ⊆ T := filter_subset _ _
  have rs : R ⊆ T := filter_subset _ _
  have cover : H ⊆ emiKeys b := by
    intro q qm
    have listed : q ∈ eldZ false false := (mem_filter.mp qm).2
    unfold emiKeys emiList
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp listed, ?_⟩)
    apply decide_eq_true_iff.mpr
    have tw : q ∈ W := (mem_filter.mp (hs qm)).1
    exact ⟨fun eq => absent (eq ▸ hs qm), fun hb eq => drop hb (eq ▸ tw)⟩
  have gt : ∀ p ∈ emiKeys b, 1 < p := by
    have all : ∀ p ∈ emiList b, 1 < p := by cases b <;> decide +kernel
    exact fun p h => all p (List.mem_toFinset.mp h)
  have listed : (∏ p ∈ emiKeys b, ctiY false p) ≤ ∏ q ∈ H, ctiY false q :=
    prod_le_prod_of_subset_of_le_one cover (fun _ h => (cti_y_pos false (gt _ h)).le)
      (fun p _ _ => cti_y_le false p)
  have rest := emi_tail D e C rs (fun _ h => (mem_filter.mp h).2)
  have split : (∏ q ∈ H, ctiY false q) * (∏ q ∈ R, ctiY false q) =
      ∏ q ∈ T, ctiY false q := prod_filter_mul_prod_filter_not T _ _
  have nn : 0 ≤ 1-2*emiR := by norm_num [emiR]
  have low := mul_le_mul listed rest nn
    ((prod_nonneg fun _ h => (cti_y_pos false (gt _ h)).le).trans listed)
  rw [split] at low
  have one : ctiL false = 1 := by norm_num [ctiL, ctiNum]
  have weight : (∏ q ∈ T, ctiY false q) ≤ arnRatio W := by
    simpa only [ctiFactor, one, one_pow, one_mul] using cti_weight false D C
  have pos : 0 ≤ cinPair b := by cases b <;> norm_num [cinPair]
  exact (emi_gap b).not_ge ((mul_le_mul_of_nonneg_left (low.trans weight) pos).trans upper)

#print axioms emi_remainder
#print axioms emi_tail
#print axioms emi_gap
#print axioms emi_forced

end FiveSeedForest
