import ElecampaneTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L : Finset ℕ} {a : Bool}

theorem elc_gt (a : Bool) (h : q ∈ elcZ a) : 1 < q := by
  have all : ∀ p ∈ elcList a, 1 < p := by cases a <;> decide +kernel
  exact all q (List.mem_toFinset.mp h)

/-- Charge each listed key at most once. In particular the surrogate
373 need not itself divide n. -/
theorem elc_listed (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2)
    (C : chrClosed n S (clvV n S true))
    (sub : L ⊆ arn_terminals (clvV n S true))
    (hit : ∀ q ∈ L, cwlKey a q ∈ elcZ a) :
    (∏ p ∈ elcZ a, ctiY false p) ≤ ∏ q ∈ L, ctiY false q := by
  have inside (q : ℕ) (qm : q ∈ L) : q ∈ clvU n S := C.1 (mem_filter.mp (sub qm)).1
  have inj : Set.InjOn (cwlKey a) ↑L :=
    fun q qm r rm => cwl_inj D large ha (inside q qm) (inside r rm)
  have cover : L.image (cwlKey a) ⊆ elcZ a := by
    intro p pm
    obtain ⟨q,qm,rfl⟩ := mem_image.mp pm
    exact hit q qm
  apply le_trans (prod_le_prod_of_subset_of_le_one cover
    (fun _ h => (cti_y_pos false (elc_gt a h)).le) (fun p _ _ => cti_y_le false p))
  rw [prod_image inj]
  apply prod_le_prod (fun q qm => (cti_y_pos false (elc_gt a (hit q qm))).le)
  intro q qm
  by_cases dv : 11 ∣ q+1
  · have sm : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
    exact (cwl_surrogate D large ha (inside q qm) (cis_eligible D C (sub qm) ⟨11,sm,dv⟩)).1
  simp [cwlKey, dv]

def elcLower (a : Bool) : ℚ :=
  cinPair true * ((∏ p ∈ elcZ a, ctiY false p) * (1-2*elcR a))

theorem elc_lower (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = crlLabels 41) (hb : ¬4 ∣ n.factorization 11)
    (ha : a = true ↔ n.factorization 11 = 2) : elcLower a ≤ arnRatio (clvU n S) := by
  have C := elc_closed D hb
  let T := arn_terminals (clvV n S true)
  let H := T.filter fun q => cwlKey a q ∈ elcZ a
  let R := T.filter fun q => cwlKey a q ∉ elcZ a
  have hs : H ⊆ T := filter_subset _ _
  have rs : R ⊆ T := filter_subset _ _
  have listed := elc_listed D large ha C hs (fun _ h => (mem_filter.mp h).2)
  have rest := elc_tail (a := a) D e C rs (fun _ h => (mem_filter.mp h).2)
  have split : (∏ q ∈ H, ctiY false q) * (∏ q ∈ R, ctiY false q) =
      ∏ q ∈ T, ctiY false q := prod_filter_mul_prod_filter_not T _ _
  have nn : 0 ≤ 1-2*elcR a := by cases a <;> norm_num [elcR]
  have low := mul_le_mul listed rest nn
    ((prod_nonneg fun _ h => (cti_y_pos false (elc_gt a h)).le).trans listed)
  rw [split] at low
  have one : ctiL false = 1 := by norm_num [ctiL, ctiNum]
  have weight : (∏ q ∈ T, ctiY false q) ≤ arnRatio (clvV n S true) := by
    simpa only [ctiFactor, one, one_pow, one_mul] using cti_weight false D C
  rw [elcLower, elc_pair D hb]
  exact mul_le_mul_of_nonneg_left (low.trans weight) (by norm_num [cinPair])

#print axioms elc_gt
#print axioms elc_listed
#print axioms elc_lower

end FiveSeedForest
