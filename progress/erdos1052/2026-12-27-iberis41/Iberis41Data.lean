import Hydrangea41Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def ibsTotal (v : ChvVector) : ℕ := v.1 + (v.2.1 + (v.2.2.1 + (v.2.2.2.1 + v.2.2.2.2)))
def ibsGet (v : ChvVector) (s : ℕ) : ℕ :=
  if s = 11 then v.1 else if s = 17 then v.2.1 else if s = 19 then v.2.2.1 else
  if s = 41 then v.2.2.2.1 else if s = 79 then v.2.2.2.2 else 0

def ibsBits (v : ChvVector) : ℕ := Nat.log2 (chvProduct 41 v)+1
def ibsRatio (v : ChvVector) : ℚ := csmRatio (ibsBits v) (chvProduct 41 v)
def ibsMu (v : ChvVector) : ℚ :=
  ∏ s ∈ crlLabels 41, hlpRate s ^ ibsGet v s

/-- The two normalized starting values after choosing the free subset G. -/
def ibsOutside (v : ChvVector) (G : Finset ℕ) : ℚ :=
  (hbwRate^15 * (hthTail 10 20 * (ibsRatio v * ∏ q ∈ hbwD, hbwW q))) /
  (hbwRate^ibsBits v * csmU false * ∏ q ∈ G, hbwW q)

def ibsBinary (v : ChvVector) (G : Finset ℕ) : ℚ :=
  (hyrTail * ∏ q ∈ G, hlbY q) / (ibsMu v * (ibsRatio v * (1+1/2^30)))

/-- The search chooses a subset of free keys G, then a subset of paid
keys E. Each paid key contributes a fixed factor to every inequality. -/
def ibsValid (v : ChvVector) (G E : Finset ℕ) : Prop :=
  G ⊆ hyrFree ∧ E ⊆ hyrPaid.toFinset ∧ ibsTotal v ≤ 13 ∧
  2 * 2^ibsBits v < 3 * chvProduct 41 v ∧
  (∀ s ∈ crlLabels 41, charge E s ≤ ibsGet v s) ∧
  ibsOutside v G * (∏ q ∈ E, 1/hbwW q) ≤ 1 ∧
  ibsBinary v G * (∏ q ∈ E, hlpCredit q) ≤ 1

theorem ibs_count (T : Finset ℕ) : ibsTotal (chvVector T 41) = oddCost (crlLabels 41) T := by
  simp [ibsTotal, chvVector, oddCost, crlLabels]

theorem ibs_get (T : Finset ℕ) {s : ℕ} (sm : s ∈ crlLabels 41) :
    ibsGet (chvVector T 41) s = charge T s := by
  simp only [crlLabels, mem_insert, mem_singleton] at sm
  rcases sm with rfl|rfl|rfl|rfl|rfl <;> simp [ibsGet, chvVector]

theorem ibs_product (T : Finset ℕ) :
    chvProduct 41 (chvVector T 41) = aubOdd (crlLabels 41) T := by
  simp [chvProduct, chvVector, aubOdd, crlLabels]

theorem ibs_mu (T : Finset ℕ) :
    ibsMu (chvVector T 41) = ∏ s ∈ crlLabels 41, hlpRate s ^ charge T s := by
  unfold ibsMu
  apply prod_congr rfl
  intro s sm
  rw [ibs_get T sm]

theorem ibs_mu_pos (v : ChvVector) : 0 < ibsMu v :=
  prod_pos (fun s _ => pow_pos (zero_lt_one.trans_le (hlp_rate s)) _)

theorem ibs_ratio_pos (v : ChvVector) : 0 < ibsRatio v := by
  unfold ibsRatio csmRatio chvProduct
  positivity

theorem ibs_keys : ∀ q ∈ hyrKeys, 1 < q ∧ (q ∉ hbwD → hbwW q = 1) := by decide +kernel

#print axioms ibs_count
#print axioms ibs_get
#print axioms ibs_product
#print axioms ibs_mu
#print axioms ibs_mu_pos
#print axioms ibs_ratio_pos
#print axioms ibs_keys

end FiveSeedForest
