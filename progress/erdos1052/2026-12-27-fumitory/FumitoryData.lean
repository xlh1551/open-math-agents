import FrangipaniComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def fmtTotal (v : ChvVector) : ℕ := v.1 + (v.2.1 + (v.2.2.1 + (v.2.2.2.1 + v.2.2.2.2)))
def fmtGet (v : ChvVector) (s : ℕ) : ℕ :=
  if s = 11 then v.1 else if s = 17 then v.2.1 else if s = 19 then v.2.2.1 else
  if s = 53 then v.2.2.2.1 else if s = 79 then v.2.2.2.2 else 0

def fmtBits (v : ChvVector) : ℕ := Nat.log2 (chvProduct 53 v)+1
def fmtRatio (v : ChvVector) : ℚ := csmRatio (fmtBits v) (chvProduct 53 v)
def fmtMu (j : EybMode) (v : ChvVector) : ℚ :=
  ∏ s ∈ crlLabels 53, ffwRate j s ^ fmtGet v s

/-- The two normalized starting values after choosing the free subset G. -/
def fmtOutside (v : ChvVector) (G : Finset ℕ) : ℚ :=
  (flbRate^21 * (eutTail * cinPair true * (fmtRatio v * ∏ q ∈ flbD, flbW q))) /
  (flbRate^fmtBits v * csmU false * ∏ q ∈ G, flbW q)

def fmtBinary (j : EybMode) (v : ChvVector) (G : Finset ℕ) : ℚ :=
  (fgpTail j * ∏ q ∈ G, eybY j q) / (fmtMu j v * (fmtRatio v * (1+1/2^30)))

/-- The search chooses a subset of free keys G, then a subset of paid
keys E. Each paid key contributes a fixed factor to every inequality. -/
def fmtValid (v : ChvVector) (G E : Finset ℕ) : Prop :=
  G ⊆ fgpFree ∧ E ⊆ fgpPaid.toFinset ∧ fmtTotal v ≤ 22 ∧
  2 * 2^fmtBits v < 3 * chvProduct 53 v ∧
  (∀ s ∈ crlLabels 53, charge E s ≤ fmtGet v s) ∧
  fmtOutside v G * (∏ q ∈ E, 1/flbW q) ≤ 1 ∧
  ∀ j : EybMode, fmtBinary j v G * (∏ q ∈ E, ffwCredit j q) ≤ 1

theorem fmt_count (T : Finset ℕ) : fmtTotal (chvVector T 53) = oddCost (crlLabels 53) T := by
  simp [fmtTotal, chvVector, oddCost, crlLabels]

theorem fmt_get (T : Finset ℕ) {s : ℕ} (sm : s ∈ crlLabels 53) :
    fmtGet (chvVector T 53) s = charge T s := by
  simp only [crlLabels, mem_insert, mem_singleton] at sm
  rcases sm with rfl|rfl|rfl|rfl|rfl <;> simp [fmtGet, chvVector]

theorem fmt_product (T : Finset ℕ) :
    chvProduct 53 (chvVector T 53) = aubOdd (crlLabels 53) T := by
  simp [chvProduct, chvVector, aubOdd, crlLabels]

theorem fmt_mu (j : EybMode) (T : Finset ℕ) :
    fmtMu j (chvVector T 53) = ∏ s ∈ crlLabels 53, ffwRate j s ^ charge T s := by
  unfold fmtMu
  apply prod_congr rfl
  intro s sm
  rw [fmt_get T sm]

theorem fmt_mu_pos (j : EybMode) (v : ChvVector) : 0 < fmtMu j v :=
  prod_pos (fun s _ => pow_pos (zero_lt_one.trans_le (ffw_rate j s)) _)

theorem fmt_ratio_pos (v : ChvVector) : 0 < fmtRatio v := by
  unfold fmtRatio csmRatio chvProduct
  positivity

theorem fmt_keys : ∀ q ∈ fgpKeys, 1 < q ∧ (q ∉ flbD → flbW q = 1) := by decide +kernel

#print axioms fmt_count
#print axioms fmt_get
#print axioms fmt_product
#print axioms fmt_mu
#print axioms fmt_mu_pos
#print axioms fmt_ratio_pos
#print axioms fmt_keys

end FiveSeedForest
