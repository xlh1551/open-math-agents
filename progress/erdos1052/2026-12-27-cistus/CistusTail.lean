import CistusFree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L : Finset ℕ} {a : Bool}

def cisFloor (a : Bool) : ℚ :=
  1607319/2000000 * ((if a then 1 else 3043421/3200000) *
    (15868421/16000000 * (2047618421/2048000000 * (12287/12288))))

theorem cis_values :
    chrY false 7 = 1607319/2000000 ∧ chrY false 31 = 3043421/3200000 ∧
    chrY false 127 = 15868421/16000000 ∧ chrY false 8191 = 2047618421/2048000000 := by
  norm_num [chrY, chrC, show chrScale false 7 = 570724 by decide,
    show chrScale false 31 = 565790 by decide, show chrScale false 127 = 52632 by decide,
    show chrScale false 8191 = 526316 by decide]

theorem cis_floor_pos (a : Bool) : 0 < cisFloor a := by
  cases a <;> norm_num [cisFloor]

theorem cis_deficit (pr : ∀ q ∈ L, 1 < q) :
    1-2*(∑ q ∈ L, (1:ℚ)/(q+1)) ≤ ∏ q ∈ L, chrY false q := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L ne ih =>
    have nn (r : ℕ) (h : r ∈ L) : 0 ≤ chrY false r :=
      (chr_y_pos false (pr r (mem_insert_of_mem h))).le
    have prior := ih (fun r h => pr r (mem_insert_of_mem h))
    have bound : (∏ r ∈ L, chrY false r) ≤ 1 :=
      prod_le_one nn (fun r _ => chr_y_le false r)
    have step := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*((1:ℚ)/(q+1)))
    have weight := mul_le_mul_of_nonneg_right (chr_loss false q) (prod_nonneg nn)
    rw [sum_insert ne, prod_insert ne]
    linarith only [prior, step, weight]

theorem cis_tail (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (sub : L ⊆ cisLeaves n S a) (seven : 7 ∉ L) (thirty : 31 ∉ L)
    (middle : 127 ∉ L) (top : 8191 ∉ L) :
    (12287:ℚ)/12288 ≤ ∏ q ∈ L, chrY false q := by
  have series := aub_series (L := L) (b := 13) ⟨6, rfl⟩ (fun q h =>
    cis_large D ha (sub h) (fun e => seven (e ▸ h)) (fun e => thirty (e ▸ h))
      (fun e => middle (e ▸ h)) (fun e => top (e ▸ h)))
  apply le_trans _ (cis_deficit (fun _ h => (cis_form D ha (sub h)).1.one_lt))
  linarith only [series]

theorem cis_remove {u z : ℚ} (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (sub : L ⊆ cisLeaves n S a) (nn : 0 ≤ z) (le : z ≤ 1) (hit : q ∈ L → z ≤ chrY false q)
    (rest : u ≤ ∏ p ∈ L.erase q, chrY false p) :
    z*u ≤ ∏ p ∈ L, chrY false p := by
  apply le_trans (mul_le_mul_of_nonneg_left rest nn)
  have pos : 0 ≤ ∏ p ∈ L.erase q, chrY false p :=
    prod_nonneg fun _ h => (chr_y_pos false (cis_form D ha (sub (mem_of_mem_erase h))).1.one_lt).le
  by_cases h : q ∈ L
  · have step := mul_le_mul_of_nonneg_right (hit h) pos
    rwa [mul_prod_erase L (chrY false) h] at step
  have step := mul_le_mul_of_nonneg_right le pos
  rw [one_mul, erase_eq_of_notMem h] at step
  rw [erase_eq_of_notMem h]
  exact step

theorem cis_free (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    cisFloor a ≤ ∏ q ∈ cisLeaves n S a, chrY false q := by
  let L := cisLeaves n S a
  have sub7 : L.erase 7 ⊆ L := erase_subset _ _
  have sub31 : (L.erase 7).erase 31 ⊆ L := (erase_subset _ _).trans sub7
  have sub127 : ((L.erase 7).erase 31).erase 127 ⊆ L := (erase_subset _ _).trans sub31
  have sub8191 : (((L.erase 7).erase 31).erase 127).erase 8191 ⊆ L :=
    (erase_subset _ _).trans sub127
  unfold cisFloor
  refine cis_remove D ha (L:=L) (q:=7) Subset.rfl (by norm_num) (by norm_num)
    (fun _ => cis_values.1.ge) ?_
  refine cis_remove D ha (q:=31) sub7 ?_ ?_ ?_ ?_
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · intro h
    rw [if_neg (fun on => cis_miss D ha on (sub7 h)), cis_values.2.1]
  refine cis_remove D ha (q:=127) sub31 (by norm_num) (by norm_num)
    (fun _ => cis_values.2.2.1.ge) ?_
  refine cis_remove D ha (q:=8191) sub127 (by norm_num) (by norm_num)
    (fun _ => cis_values.2.2.2.ge) ?_
  exact cis_tail D ha sub8191 (by simp) (by simp) (by simp) (by simp)

#print axioms cis_values
#print axioms cis_floor_pos
#print axioms cis_deficit
#print axioms cis_tail
#print axioms cis_remove
#print axioms cis_free

end FiveSeedForest
