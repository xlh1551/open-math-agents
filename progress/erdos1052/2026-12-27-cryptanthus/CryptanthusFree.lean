import CryptanthusRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L R C : Finset ℕ} {b : Bool}

theorem cyp_right (D : Data n S)
    (closed : chrClosed n S (csmW n S b L))
    (h : q ∈ ctoPaid n S b L) : cisEligible S q :=
  cis_eligible D closed (mem_filter.mp h).1 (mem_filter.mp h).2

theorem cyp_form (D : Data n S)
    (closed : chrClosed n S (csmW n S b L))
    (h : q ∈ ctoLeaves n S b L) :
    q.Prime ∧ ∃ v : ℕ, Odd v ∧ q+1 = 2^v := by
  rcases mem_union.mp h with m|m
  · exact ced_form D m
  obtain ⟨leaf, free⟩ := mem_filter.mp m
  obtain ⟨pr, res⟩ := ced_spec D (csm_sub D b L (mem_filter.mp leaf).1)
  have supp := chr_support D closed leaf
  have same : (q+1).primeFactors = {2} := by
    ext p
    constructor
    · intro pm
      rcases mem_insert.mp (supp pm) with eq|sm
      · exact mem_singleton.mpr eq
      exact (free ⟨p, sm, Nat.dvd_of_mem_primeFactors pm⟩).elim
    intro pm
    rw [mem_singleton.mp pm]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, Nat.succ_ne_zero q⟩
  let v := (q+1).factorization 2
  have form : q+1 = 2^v := by
    have eq := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)
    rwa [same, prod_singleton] at eq
  refine ⟨pr, v, ?_, form⟩
  apply Nat.odd_iff.mpr
  by_contra bad
  have even : v = 2*(v/2) := by omega
  have mod := (show Nat.ModEq 3 (2^2) 1 by decide).pow (v/2)
  rw [←pow_mul, ←even, one_pow, ←form] at mod
  change (q+1)%3 = 1 at mod
  omega

theorem cyp_large (D : Data n S)
    (closed : chrClosed n S (csmW n S b L))
    (h : q ∈ ctoLeaves n S b L) (h7 : q ≠ 7) (h31 : q ≠ 31)
    (h127 : q ≠ 127) (h8191 : q ≠ 8191) :
    ∃ v : ℕ, 15 < v ∧ Odd v ∧ q+1 = 2^v := by
  obtain ⟨pr, v, odd, eq⟩ := cyp_form D closed h
  refine ⟨v, ?_, odd, eq⟩
  by_contra! low
  have vo := Nat.odd_iff.mp odd
  have cases : v = 1 ∨ v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 9 ∨ v = 11 ∨ v = 13 ∨ v = 15 := by omega
  have lo := pr.two_le
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · omega
  · omega
  · omega
  · rw [show q = 511 by omega] at pr
    norm_num at pr
  · rw [show q = 2047 by omega] at pr
    norm_num at pr
  · omega
  rw [show q = 32767 by omega] at pr
  norm_num at pr

theorem cyp_outside (D : Data n S)
    (closed : chrClosed n S (csmW n S b L)) (h : q ∈ ctoFree n S b L)
    (miss : q ∉ ([7,31,127] : List ℕ)) : 1 ≤ ctiFactor true q := by
  by_cases eq : q = 8191
  · rw [eq]
    exact cti_last
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at miss
  obtain ⟨h7, h31, h127⟩ := miss
  obtain ⟨v, big, _, step⟩ := cyp_large D closed (mem_union.mpr (Or.inr h)) h7 h31 h127 eq
  have high : 13000 < q+1 := by
    rw [step]
    exact lt_of_lt_of_le (by decide : 13000 < 2^16)
      (Nat.pow_le_pow_right (by decide : 0 < 2) big)
  have qm := (mem_filter.mp (mem_filter.mp h).1).1
  exact cti_tail (ced_spec D (csm_sub D b L qm)).2 high

theorem cyp_free_tail (D : Data n S)
    (closed : chrClosed n S (csmW n S b R))
    (sub : L ⊆ ctoLeaves n S b R) (seven : 7 ∉ L) (thirty : 31 ∉ L)
    (middle : 127 ∉ L) (top : 8191 ∉ L) :
    (49151:ℚ)/49152 ≤ ∏ q ∈ L, ctiY false q := by
  have series := aub_series (L := L) (b := 15) ⟨7, rfl⟩ (fun q h =>
    cyp_large D closed (sub h) (fun e => seven (e ▸ h)) (fun e => thirty (e ▸ h))
      (fun e => middle (e ▸ h)) (fun e => top (e ▸ h)))
  apply le_trans _ (cto_deficit (fun _ h => (cyp_form D closed (sub h)).1.one_lt))
  linarith only [series]

theorem cyp_remove {u z : ℚ} (D : Data n S)
    (closed : chrClosed n S (csmW n S b R))
    (sub : L ⊆ ctoLeaves n S b R) (nn : 0 ≤ z) (le : z ≤ 1) (hit : q ∈ L → z ≤ ctiY false q)
    (rest : u ≤ ∏ p ∈ L.erase q, ctiY false p) :
    z*u ≤ ∏ p ∈ L, ctiY false p := by
  apply le_trans (mul_le_mul_of_nonneg_left rest nn)
  have pos : 0 ≤ ∏ p ∈ L.erase q, ctiY false p :=
    prod_nonneg fun _ h => (cti_y_pos false (cyp_form D closed (sub (mem_of_mem_erase h))).1.one_lt).le
  by_cases h : q ∈ L
  · have step := mul_le_mul_of_nonneg_right (hit h) pos
    rwa [mul_prod_erase L (ctiY false) h] at step
  have step := mul_le_mul_of_nonneg_right le pos
  rw [one_mul, erase_eq_of_notMem h] at step
  rw [erase_eq_of_notMem h]
  exact step

theorem cyp_free (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (closed : chrClosed n S (csmW n S b R)) (sub : L ⊆ ctoLeaves n S b R) :
    ctoFloor b ≤ ∏ q ∈ L, ctiY false q := by
  have sub7 : L.erase 7 ⊆ L := erase_subset _ _
  have sub31 : (L.erase 7).erase 31 ⊆ L := (erase_subset _ _).trans sub7
  have sub127 : ((L.erase 7).erase 31).erase 127 ⊆ L := (erase_subset _ _).trans sub31
  have sub8191 : (((L.erase 7).erase 31).erase 127).erase 8191 ⊆ L :=
    (erase_subset _ _).trans sub127
  unfold ctoFloor
  refine cyp_remove D closed (L:=L) (q:=7) sub (by norm_num) (by norm_num)
    (fun _ => cti_values.1.ge) ?_
  refine cyp_remove D closed (q:=31) (sub7.trans sub) ?_ ?_ ?_ ?_
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · intro h
    rw [if_neg (fun on => cto_miss D hb on R (sub (sub7 h))), cti_values.2.1]
  refine cyp_remove D closed (q:=127) (sub31.trans sub) (by norm_num) (by norm_num)
    (fun _ => cti_values.2.2.1.ge) ?_
  refine cyp_remove D closed (q:=8191) (sub127.trans sub) (by norm_num) (by norm_num)
    (fun _ => cti_values.2.2.2.ge) ?_
  exact cyp_free_tail D closed (sub8191.trans sub) (by simp) (by simp) (by simp) (by simp)

theorem cyp_binary_free (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (closed : chrClosed n S (csmW n S b L)) : ctoFloor b ≤ ∏ q ∈ cedFree n S, ctiY false q :=
  cyp_free D hb closed (fun _ m => mem_union.mpr (Or.inl m))

def cypSmall (q : ℕ) : ℚ :=
  ctiL true ^ (if q = 7 then 3 else if q = 31 then 5 else 7) * ctiY true q

def cypF (C : Finset ℕ) : ℚ := ∏ q ∈ C, cypSmall q

def cypZ (C : Finset ℕ) : ℚ := ∏ q ∈ C, ctiY false q

theorem cyp_small (h : q ∈ ({7,31,127} : Finset ℕ)) :
    cypSmall q = ctiFactor true q := by
  have eq : branchCost q = (if q = 7 then 3 else if q = 31 then 5 else 7) := by
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> exact cti_order (by decide) (by decide)
  rw [ctiFactor, eq, cypSmall]

theorem cyp_factors (sub : C ⊆ {7,31,127}) : 0 < cypZ C ∧ cypZ C ≤ cypF C := by
  have pos (q : ℕ) (m : q ∈ C) : 0 < ctiY false q := by
    apply cti_y_pos
    have hit := sub m
    simp only [mem_insert, mem_singleton] at hit
    rcases hit with rfl|rfl|rfl <;> decide
  refine ⟨prod_pos pos, prod_le_prod (fun q m => (pos q m).le) ?_⟩
  intro q m
  rw [cyp_small (sub m)]
  have hit := sub m
  exact cti_free (by simp at hit ⊢; tauto)

/-- Record the exact outside free factors on the three early powers of two.
The binary free leaves avoid these terminals, and any remaining outside
free leaf contributes at least one at the outside rate. -/
theorem cyp_split_free (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (closed : chrClosed n S (csmW n S b L))
    (eq : C = ctoFree n S b L ∩ {7,31,127}) :
    C ⊆ {7,31,127} ∧ (b = true → 31 ∉ C) ∧
    ctoFloor b ≤ (∏ q ∈ cedFree n S, ctiY false q) * cypZ C ∧
    cypF C ≤ ∏ q ∈ ctoFree n S b L, ctiFactor true q := by
  have sub : C ⊆ ctoFree n S b L := by rw [eq]; exact inter_subset_left
  have small : C ⊆ {7,31,127} := by rw [eq]; exact inter_subset_right
  have union : cedFree n S ∪ C ⊆ ctoLeaves n S b L :=
    fun _ h => mem_union.mpr ((mem_union.mp h).imp_right (fun m => sub m))
  refine ⟨small, fun on m => cto_miss D hb on L (mem_union.mpr (Or.inr (sub m))), ?_, ?_⟩
  · have step := cyp_free D hb closed union
    rwa [prod_union ((cto_free_disjoint n S b L).mono_right sub)] at step
  have rest : 1 ≤ ∏ q ∈ ctoFree n S b L \ C, ctiFactor true q := by
    apply one_le_prod
    intro q qm
    obtain ⟨h, miss⟩ := mem_sdiff.mp qm
    apply cyp_outside D closed h
    intro early
    rw [eq] at miss
    exact miss (mem_inter.mpr ⟨h, by simpa using early⟩)
  have value : cypF C = ∏ q ∈ C, ctiFactor true q :=
    prod_congr rfl fun _ m => cyp_small (small m)
  rw [←prod_sdiff sub, ←value]
  have pos := cyp_factors small
  exact le_mul_of_one_le_left (pos.1.le.trans pos.2) rest

#print axioms cyp_right
#print axioms cyp_form
#print axioms cyp_large
#print axioms cyp_outside
#print axioms cyp_free_tail
#print axioms cyp_remove
#print axioms cyp_free
#print axioms cyp_binary_free
#print axioms cyp_small
#print axioms cyp_factors
#print axioms cyp_split_free

end FiveSeedForest
