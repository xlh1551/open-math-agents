import Alisma53Lookup

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

/-- Use the wider support at the smaller cap. An outer product beyond
both caps leaves this branch unresolved. -/
def aliTier (B C : List ℕ) (T U : ℕ → ℕ) (test : ℕ → Bool) (J : List ℕ)
    (lo top j h k i x y : ℕ) : Bool :=
  if top/2^i ≤ 2^35 then aliLookup B T test J lo top j h k i x y
  else decide (top/2^i ≤ 2^44) && aliLookup C U test J lo top j h k i x y

/-- When more than one prime may be a nonroot, use the full generator.
Otherwise verify the normalization guards, then use the residue tables. -/
def aliVisit (B C : List ℕ) (T U : ℕ → ℕ) (test : ℕ → ℕ → Bool) (J : List ℕ)
    (lo top j h k x y : ℕ) : Bool :=
  if h ≤ k+1 then
    decide (0 < h ∧ h ≤ j ∧ j ≤ 55 ∧ 2^(55-j) ∣ y) &&
      (List.range (j-h+1)).all fun a =>
        let i := a+1
        top.blt (2^i) || aliTier B C T U (test i) J lo top j h k i x y
  else oxsVisit test J lo top (j-h+1)

variable {B C J : List ℕ} {T U : ℕ → ℕ} {n lo top j h k i x y p w : ℕ} {S Y : Finset ℕ}

theorem ali_tier {test : ℕ → Bool} (small : aliCertified B T 35)
    (large : aliCertified C U 44) (low : lo < 2^i*w) (high : 2^i*w ≤ top)
    (cover : oxsCover w (oxsPrimes J))
    (classes : (i = 1 ∧ w%1536 = 1) ∨
      (h = k+1 ∧ Nat.ModEq 1536 (aldCoeff j h i x y*w) (aldRight j h i x)))
    (ok : aliTier B C T U test J lo top j h k i x y = true) :
    test (2^i*w) = true := by
  unfold aliTier at ok
  split at ok
  · rename_i cap
    exact ali_lookup small cap low high cover classes ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ali_lookup large ok.1 low high cover classes ok.2

/-- A successful visit reaches the least actual prime with its exact
shift cost. The normalized balance of the child supplies the second
residue class when the necessary root test fails. -/
theorem ali_visit {test : ℕ → ℕ → Bool} (cert35 : aliCertified B T 35)
    (cert44 : aliCertified C U 44) (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (step : orrStep (kdnOutside n S false) Y J.toFinset S lo top (j-h+1) p)
    (next : ord53State n S (insert p Y) (p+1) (j-branchCost p) (h-1)
      (ord53Next k p) (x*p) (y*(p+1)) (orrFree p J))
    (ok : aliVisit B C T U test J lo top j h k x y = true) :
    test (branchCost p) (p+1) = true := by
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  unfold aliVisit at ok
  split at ok
  case isFalse => exact oxs_complete D shape ha hb step ok
  rename_i gap
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨pos,budget,cap,dyadic⟩,all⟩ := ok
  have dvd : 2^branchCost p ∣ p+1 :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mpr le_rfl
  obtain ⟨w,eq⟩ := dvd
  have cover := oxs_cover D shape ha hb step eq
  obtain ⟨_,_,bottom,high,_,_,one,fit,_⟩ := step
  have classes := ald_classes D large cost at60 pos gap one (by omega) cap dyadic eq next
  have low : lo < p+1 := Nat.lt_succ_of_le bottom
  rw [eq] at low high ⊢
  have wp : 0 < w := Nat.pos_of_ne_zero fun zero => by rw [zero, mul_zero] at low; omega
  have within := (Nat.le_mul_of_pos_right _ wp).trans high
  have check := List.all_eq_true.mp all (branchCost p-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel one, ger_blt within, Bool.false_or] at check
  exact ali_tier cert35 cert44 low high cover classes check

#print axioms ali_tier
#print axioms ali_visit

end FiveSeedForest
