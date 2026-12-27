import CotinusComplete

/-! ## Cotoneaster · Lists -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def ctoFortyOne : List ℕ := [
  37, 43, 67, 151, 157, 163, 241, 271, 373,
  577, 607, 631, 967, 1087, 1291, 2311, 2887, 3001,
  3343, 3361, 3607, 4597, 5167, 5323, 10111, 11551, 12007,
  13903, 14431, 17137, 19843, 21487, 22303, 24547]

def ctoFiftyThree : List ℕ := [
  37, 43, 67, 151, 157, 211, 241, 271, 373,
  577, 607, 631, 967, 1087, 1291, 1801, 2311, 2887,
  3001, 3343, 3391, 4027, 4597, 4663, 5167, 5323, 7207,
  10111, 11551, 12007, 13567, 13903, 16111, 16747, 21487, 22153,
  24547]

def ctoList : List ℕ := [
  37, 43, 67, 151, 157, 163, 211, 241, 271,
  373, 577, 607, 631, 967, 1087, 1291, 1801, 2311,
  2887, 3001, 3343, 3361, 3391, 3607, 4027, 4597, 4663,
  5167, 5323, 7207, 10111, 11551, 12007, 13567, 13903, 14431,
  16111, 16747, 17137, 19843, 21487, 22153, 22303, 24547]

def ctoSelect (S : Finset ℕ) : List ℕ :=
  if 41 ∈ S then ctoFortyOne else ctoFiftyThree

def ctoZ (S : Finset ℕ) := (ctoSelect S).toFinset

theorem cto_list (S : Finset ℕ) : ctoZ S ⊆ ctoList.toFinset := by
  intro q h
  rw [ctoZ, List.mem_toFinset, ctoSelect] at h
  apply List.mem_toFinset.mpr
  split at h
  · exact (show ∀ p ∈ ctoFortyOne, p ∈ ctoList by decide +kernel) q h
  exact (show ∀ p ∈ ctoFiftyThree, p ∈ ctoList by decide +kernel) q h

#print axioms cto_list

end FiveSeedForest

/-! ## Cotoneaster · Coverage -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n q : ℕ} {S : Finset ℕ}

theorem cto_smooth (ps : List ℕ) (f : ℕ → ℕ) (nd : ps.Nodup)
    (pr : ∀ p ∈ ps, p.Prime) (hi : (∏ p ∈ ps.toFinset, p^f p) ≤ 32768) :
    (∏ p ∈ ps.toFinset, p^f p) ∈ cspSmooth 32768 1 ps := by
  induction ps with
  | nil => simp [cspSmooth]
  | cons p ps ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have miss : p ∉ ps.toFinset := by simpa using fresh
    rw [List.toFinset_cons, prod_insert miss] at hi ⊢
    have pp := pr p (by simp)
    have facts (s : ℕ) (h : s ∈ ps) := pr s (List.mem_cons_of_mem _ h)
    have pos : 0 < ∏ s ∈ ps.toFinset, s^f s :=
      prod_pos fun s sm => pow_pos (facts s (List.mem_toFinset.mp sm)).pos _
    have lb := Nat.le_mul_of_pos_left (∏ s ∈ ps.toFinset, s^f s) (pow_pos pp.pos (f p))
    rw [cspSmooth]
    exact List.mem_flatMap.mpr ⟨_, ih rest facts (lb.trans hi),
      csp_powers pp hi (csp_limit pp pos hi (by decide))⟩

theorem cto_cover {t : ℕ} (ht : t = 41 ∨ t = 53) (shape : S = crlLabels t)
    (h : cisEligible S q) (hi : q+1 ≤ 32768) : q ∈ ctoZ S := by
  let ps := 2 :: cspLabels t
  have nd : ps.Nodup ∧ ∀ p ∈ ps, p.Prime := by
    unfold ps
    rcases ht with rfl|rfl <;> decide
  have labels : S = (cspLabels t).toFinset := by
    rw [shape]
    ext p
    simp [crlLabels, cspLabels]
  have eq : q+1 = ∏ p ∈ ps.toFinset, p^((q+1).factorization p) := by
    rw [show ps.toFinset = insert 2 S by rw [labels, List.toFinset_cons]]
    refine (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)).trans ?_
    apply prod_subset h.2.2.1
    intro p _ out
    have z : (q+1).factorization p = 0 := by
      by_contra ne
      exact out (by simpa only [←Nat.support_factorization, Finsupp.mem_support_iff] using ne)
    rw [z, pow_zero]
  have hit : q+1 ∈ cspSmooth 32768 1 ps := by
    exact eq.symm ▸ cto_smooth ps (q+1).factorization nd.1 nd.2 (eq ▸ hi)
  obtain ⟨s, sm, dv⟩ := h.2.2.2
  rw [labels, List.mem_toFinset] at sm
  have test : ∀ y ∈ cspSmooth 32768 1 ps, (y-1)%6 = 1 →
      (∃ p ∈ cspLabels t, p ∣ y) → cspSieve (y-1) = true → y-1 ∈ ctoSelect S := by
    unfold ps
    rw [shape]
    rcases ht with rfl|rfl <;> decide +kernel
  exact List.mem_toFinset.mpr (test _ hit h.2.1 ⟨s, sm, dv⟩ (csp_sieve h.1))

theorem cto_hit (D : Data n S) {q : ℕ} (h : cisEligible S q) :
    q ∈ ctoZ S ∨ 32768 < q+1 := by
  rcases lt_or_ge 32768 (q+1) with gt|le
  · exact Or.inr gt
  left
  rcases D.shape with ht|ht
  · exact cto_cover (t := 41) (Or.inl rfl) ht h le
  exact cto_cover (t := 53) (Or.inr rfl) ht h le

#print axioms cto_smooth
#print axioms cto_cover
#print axioms cto_hit

end FiveSeedForest

/-! ## Cotoneaster · Terminals -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L : Finset ℕ} {b : Bool}

noncomputable def ctoPaid (n : ℕ) (S : Finset ℕ) (b : Bool) (L : Finset ℕ) :=
  (arn_terminals (csmW n S b L)).filter fun q => ∃ s ∈ S, s ∣ q+1

noncomputable def ctoFree (n : ℕ) (S : Finset ℕ) (b : Bool) (L : Finset ℕ) :=
  (arn_terminals (csmW n S b L)).filter fun q => ¬ ∃ s ∈ S, s ∣ q+1

noncomputable def ctoLeaves (n : ℕ) (S : Finset ℕ) (b : Bool) (L : Finset ℕ) :=
  cedFree n S ∪ ctoFree n S b L

theorem cto_right (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L)
    (h : q ∈ ctoPaid n S b L) : cisEligible S q :=
  cis_eligible D (csm_closed D hb roots) (mem_filter.mp h).1 (mem_filter.mp h).2

theorem cto_paid_disjoint (n : ℕ) (S : Finset ℕ) (b : Bool) (L : Finset ℕ) :
    Disjoint (cedPaid n S) (ctoPaid n S b L) := by
  apply disjoint_left.mpr
  intro q left right
  exact disjoint_left.mp (csm_disjoint n S b L) (ctr_member left)
    (mem_filter.mp (mem_filter.mp right).1).1

theorem cto_free_disjoint (n : ℕ) (S : Finset ℕ) (b : Bool) (L : Finset ℕ) :
    Disjoint (cedFree n S) (ctoFree n S b L) := by
  apply disjoint_left.mpr
  intro q left right
  exact disjoint_left.mp (csm_disjoint n S b L) (mem_filter.mp (mem_filter.mp left).1).1
    (mem_filter.mp (mem_filter.mp right).1).1

theorem cto_form (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L)
    (h : q ∈ ctoLeaves n S b L) :
    q.Prime ∧ ∃ v : ℕ, Odd v ∧ q+1 = 2^v := by
  rcases mem_union.mp h with m|m
  · exact ced_form D m
  obtain ⟨leaf, free⟩ := mem_filter.mp m
  obtain ⟨pr, res⟩ := ced_spec D (csm_sub D b L (mem_filter.mp leaf).1)
  have supp := chr_support D (csm_closed D hb roots) leaf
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

theorem cto_miss (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (on : b = true) (L : Finset ℕ) : 31 ∉ ctoLeaves n S b L := by
  intro h
  apply csm_omit31 D hb on L
  rcases mem_union.mp h with left|right
  · exact mem_union.mpr (Or.inl (mem_filter.mp (mem_filter.mp left).1).1)
  exact mem_union.mpr (Or.inr (mem_filter.mp (mem_filter.mp right).1).1)

#print axioms cto_right
#print axioms cto_paid_disjoint
#print axioms cto_free_disjoint
#print axioms cto_form
#print axioms cto_miss

end FiveSeedForest

/-! ## Cotoneaster · Free -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L : Finset ℕ} {b : Bool}

theorem cto_large (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L)
    (h : q ∈ ctoLeaves n S b L) (h7 : q ≠ 7) (h31 : q ≠ 31)
    (h127 : q ≠ 127) (h8191 : q ≠ 8191) :
    ∃ v : ℕ, 15 < v ∧ Odd v ∧ q+1 = 2^v := by
  obtain ⟨pr, v, odd, eq⟩ := cto_form D hb roots h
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

theorem cto_outside (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) (h : q ∈ ctoFree n S b L)
    (miss : q ∉ ([7,31,127] : List ℕ)) : 1 ≤ ctiFactor true q := by
  by_cases eq : q = 8191
  · rw [eq]
    exact cti_last
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at miss
  obtain ⟨h7, h31, h127⟩ := miss
  obtain ⟨v, big, _, step⟩ := cto_large D hb roots (mem_union.mpr (Or.inr h)) h7 h31 h127 eq
  have high : 13000 < q+1 := by
    rw [step]
    exact lt_of_lt_of_le (by decide : 13000 < 2^16)
      (Nat.pow_le_pow_right (by decide : 0 < 2) big)
  have qm := (mem_filter.mp (mem_filter.mp h).1).1
  exact cti_tail (ced_spec D (csm_sub D b L qm)).2 high

theorem cto_transfer (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) (h : q ∈ ctoFree n S b L) :
    ctiY false q ≤ ctiFactor true q := by
  by_cases small : q ∈ ([7,31,127] : List ℕ)
  · exact cti_free (by simp at small ⊢; tauto)
  exact (cti_y_le false q).trans (cto_outside D hb roots h small)

def ctoBoost : ℚ := 2001/2000

/-- A single small outside terminal supplies the extra factor. The other
outside free leaves are assessed at their binary values. -/
theorem cto_bonus (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) (h : q ∈ ctoFree n S b L)
    (small : q ∈ ([7,31,127] : List ℕ)) :
    ctoBoost * (∏ p ∈ ctoFree n S b L, ctiY false p) ≤
      ∏ p ∈ ctoFree n S b L, ctiFactor true p := by
  let W := ctoFree n S b L
  have pos (p : ℕ) (m : p ∈ W) : 0 ≤ ctiY false p :=
    (cti_y_pos false (cto_form D hb roots (mem_union.mpr (Or.inr m))).1.one_lt).le
  have prior : (∏ p ∈ W.erase q, ctiY false p) ≤ ∏ p ∈ W.erase q, ctiFactor true p :=
    prod_le_prod (fun p m => pos p (mem_of_mem_erase m))
      (fun p m => cto_transfer D hb roots (mem_of_mem_erase m))
  have nn : 0 ≤ ctiFactor true q := (pos q h).trans (cto_transfer D hb roots h)
  rw [←mul_prod_erase W (ctiY false) h, ←mul_prod_erase W (ctiFactor true) h, ←mul_assoc]
  exact mul_le_mul (cti_gain small) prior
    (prod_nonneg fun p m => pos p (mem_of_mem_erase m)) nn

#print axioms cto_large
#print axioms cto_outside
#print axioms cto_transfer
#print axioms cto_bonus

end FiveSeedForest

/-! ## Cotoneaster · Tail -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L R : Finset ℕ} {b : Bool}

def ctoFloor (a : Bool) : ℚ :=
  6429641/8000000 * ((if a then 1 else 7608879/8000000) *
    (126995749/128000000 * (2047618421/2048000000 * (49151/49152))))

theorem cto_floor_pos (a : Bool) : 0 < ctoFloor a := by
  cases a <;> norm_num [ctoFloor]

theorem cto_deficit (pr : ∀ q ∈ L, 1 < q) :
    1-2*(∑ q ∈ L, (1:ℚ)/(q+1)) ≤ ∏ q ∈ L, ctiY false q := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L ne ih =>
    have nn (r : ℕ) (h : r ∈ L) : 0 ≤ ctiY false r :=
      (cti_y_pos false (pr r (mem_insert_of_mem h))).le
    have prior := ih (fun r h => pr r (mem_insert_of_mem h))
    have bound : (∏ r ∈ L, ctiY false r) ≤ 1 :=
      prod_le_one nn (fun r _ => cti_y_le false r)
    have step := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*((1:ℚ)/(q+1)))
    have weight := mul_le_mul_of_nonneg_right (cti_loss false q) (prod_nonneg nn)
    rw [sum_insert ne, prod_insert ne]
    linarith only [prior, step, weight]

theorem cto_tail (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b R)
    (sub : L ⊆ ctoLeaves n S b R) (seven : 7 ∉ L) (thirty : 31 ∉ L)
    (middle : 127 ∉ L) (top : 8191 ∉ L) :
    (49151:ℚ)/49152 ≤ ∏ q ∈ L, ctiY false q := by
  have series := aub_series (L := L) (b := 15) ⟨7, rfl⟩ (fun q h =>
    cto_large D hb roots (sub h) (fun e => seven (e ▸ h)) (fun e => thirty (e ▸ h))
      (fun e => middle (e ▸ h)) (fun e => top (e ▸ h)))
  apply le_trans _ (cto_deficit (fun _ h => (cto_form D hb roots (sub h)).1.one_lt))
  linarith only [series]

theorem cto_remove {u z : ℚ} (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b R)
    (sub : L ⊆ ctoLeaves n S b R) (nn : 0 ≤ z) (le : z ≤ 1) (hit : q ∈ L → z ≤ ctiY false q)
    (rest : u ≤ ∏ p ∈ L.erase q, ctiY false p) :
    z*u ≤ ∏ p ∈ L, ctiY false p := by
  apply le_trans (mul_le_mul_of_nonneg_left rest nn)
  have pos : 0 ≤ ∏ p ∈ L.erase q, ctiY false p :=
    prod_nonneg fun _ h => (cti_y_pos false (cto_form D hb roots (sub (mem_of_mem_erase h))).1.one_lt).le
  by_cases h : q ∈ L
  · have step := mul_le_mul_of_nonneg_right (hit h) pos
    rwa [mul_prod_erase L (ctiY false) h] at step
  have step := mul_le_mul_of_nonneg_right le pos
  rw [one_mul, erase_eq_of_notMem h] at step
  rw [erase_eq_of_notMem h]
  exact step

theorem cto_free (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b R) (sub : L ⊆ ctoLeaves n S b R) :
    ctoFloor b ≤ ∏ q ∈ L, ctiY false q := by
  have sub7 : L.erase 7 ⊆ L := erase_subset _ _
  have sub31 : (L.erase 7).erase 31 ⊆ L := (erase_subset _ _).trans sub7
  have sub127 : ((L.erase 7).erase 31).erase 127 ⊆ L := (erase_subset _ _).trans sub31
  have sub8191 : (((L.erase 7).erase 31).erase 127).erase 8191 ⊆ L :=
    (erase_subset _ _).trans sub127
  unfold ctoFloor
  refine cto_remove D hb roots (L:=L) (q:=7) sub (by norm_num) (by norm_num)
    (fun _ => cti_values.1.ge) ?_
  refine cto_remove D hb roots (q:=31) (sub7.trans sub) ?_ ?_ ?_ ?_
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · intro h
    rw [if_neg (fun on => cto_miss D hb on R (sub (sub7 h))), cti_values.2.1]
  refine cto_remove D hb roots (q:=127) (sub31.trans sub) (by norm_num) (by norm_num)
    (fun _ => cti_values.2.2.1.ge) ?_
  refine cto_remove D hb roots (q:=8191) (sub127.trans sub) (by norm_num) (by norm_num)
    (fun _ => cti_values.2.2.2.ge) ?_
  exact cto_tail D hb roots (sub8191.trans sub) (by simp) (by simp) (by simp) (by simp)

#print axioms cto_floor_pos
#print axioms cto_deficit
#print axioms cto_tail
#print axioms cto_remove
#print axioms cto_free

end FiveSeedForest

/-! ## Cotoneaster · Complete -/

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S L : Finset ℕ} {b : Bool}

theorem cto_binary (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) : ctoFloor b ≤ ∏ q ∈ cedFree n S, ctiY false q :=
  cto_free D hb roots (fun _ m => mem_union.mpr (Or.inl m))

/-- Factor out any gain available on the outside free leaves before using
the common lower bound for the union of the two disjoint free sets. -/
theorem cto_union {u : ℚ} (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) (nn : 0 ≤ u)
    (gain : u * (∏ q ∈ ctoFree n S b L, ctiY false q) ≤
      ∏ q ∈ ctoFree n S b L, ctiFactor true q) :
    u * ctoFloor b ≤ (∏ q ∈ cedFree n S, ctiY false q) *
      (∏ q ∈ ctoFree n S b L, ctiFactor true q) := by
  have first := cto_free D hb roots (L := ctoLeaves n S b L) Subset.rfl
  rw [ctoLeaves, prod_union (cto_free_disjoint n S b L)] at first
  apply le_trans (mul_le_mul_of_nonneg_left first nn)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left gain ((cto_floor_pos b).le.trans (cto_binary D hb roots))

theorem cto_plain (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) :
    ctoFloor b ≤ (∏ q ∈ cedFree n S, ctiY false q) *
      (∏ q ∈ ctoFree n S b L, ctiFactor true q) := by
  rw [←one_mul (ctoFloor b)]
  apply cto_union D hb roots zero_le_one
  rw [one_mul]
  exact prod_le_prod
    (fun _ h => (cti_y_pos false (cto_form D hb roots (mem_union.mpr (Or.inr h))).1.one_lt).le)
    (fun _ h => cto_transfer D hb roots h)

/-- Either a small outside free leaf supplies the factor 2001/2000,
or the entire outside free product is at least one. -/
theorem cto_complete (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) :
    ctoBoost * ctoFloor b ≤ (∏ q ∈ cedFree n S, ctiY false q) *
      (∏ q ∈ ctoFree n S b L, ctiFactor true q) ∨
    1 ≤ ∏ q ∈ ctoFree n S b L, ctiFactor true q := by
  by_cases hit : ∃ q ∈ ctoFree n S b L, q ∈ ([7,31,127] : List ℕ)
  · obtain ⟨q, h, small⟩ := hit
    exact Or.inl (cto_union D hb roots (by norm_num [ctoBoost]) (cto_bonus D hb roots h small))
  exact Or.inr (one_le_prod (fun q h => cto_outside D hb roots h (fun m => hit ⟨q, h, m⟩)))

#print axioms cto_binary
#print axioms cto_union
#print axioms cto_plain
#print axioms cto_complete

end FiveSeedForest
