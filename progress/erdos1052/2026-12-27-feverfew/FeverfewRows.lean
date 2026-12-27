import EyebrightComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog EybMode

set_option maxHeartbeats 160000000
set_option maxRecDepth 16000

/-- The label premiums in millionths on 11, 17, 19, 53, 79. -/
def ffwP (m : EybMode) (s : ℕ) : ℕ :=
  let v : ℕ × ℕ × ℕ × ℕ × ℕ :=
    match m with
    | primary => (28,25,25,3,3)
    | secondary => (12,12,9,3,4)
    | tertiary => (10000,15,4,2,10)
  if s = 11 then v.1 else if s = 17 then v.2.1 else if s = 19 then v.2.2.1
  else if s = 53 then v.2.2.2.1 else if s = 79 then v.2.2.2.2 else 0

def ffwFactor (m : EybMode) (k s : ℕ) : ℕ := if s ∣ k then 1000000 + ffwP m s else 1000000
def ffwNum (m : EybMode) (k : ℕ) : ℕ := ∏ s ∈ crlLabels 53, ffwFactor m k s

/-- Clear the denominators in Ret(q) ≤ Base(k) · Y(qk−1). A larger
integer z in place of the parent coefficient strengthens this test. -/
def ffwTest (m : EybMode) (q k z : ℕ) : Prop :=
  ffwNum m k * (1000000 + z) + 1000000^5 * (q*k*1000000) ≤
    ffwNum m k * (q*k*1000000) + 1000000^5 * (k*eybScale m q)

instance ffwTestDec (m : EybMode) (q k z : ℕ) : Decidable (ffwTest m q k z) := by
  unfold ffwTest
  infer_instance

def ffwDivs : List ℕ := [
  5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,67,71,73,79,83,89,97,103,107,109,
  127,131,139,149,167,173,181,191,211,223,233,263,271,283,293,307,331,379,421,
  433,463,499,547,659,709,811,829,1109,1153,1427,1493,2003,2633,2969,3407,3803,
  6011,7589,17029]

abbrev ffwRow (m : EybMode) (k : ℕ) : Prop := ∀ q ∈ eybKeys m,
  ffwTest m q k 1000000 ∨
  (∃ d ∈ ffwDivs, 2 ≤ d ∧ d < q*k-1 ∧ d ∣ q*k-1) ∨
  ffwTest m q k (eybScale m (q*k-1))

theorem ffw_short (m : EybMode) : ∀ k ∈ [2,8,32,38], ffwRow m k := by
  cases m <;> decide +kernel

theorem ffw_middle (m : EybMode) : ∀ k ∈ [44,68,128,152,158,176,212,242], ffwRow m k := by
  cases m <;> decide +kernel

theorem ffw_long (m : EybMode) :
    ∀ k ∈ [272,374,512,578,608,632,704,722,836,848,968,1088,1166,1292,1496,1802], ffwRow m k := by
  cases m <;> decide +kernel

theorem ffw_rows (m : EybMode) : ∀ k ∈ eybKs, ffwRow m k := by
  change ∀ k ∈ ([2,8,32,38] ++ [44,68,128,152,158,176,212,242] ++
    [272,374,512,578,608,632,704,722,836,848,968,1088,1166,1292,1496,1802] : List ℕ), ffwRow m k
  rw [List.forall_mem_append, List.forall_mem_append]
  exact ⟨⟨ffw_short m, ffw_middle m⟩, ffw_long m⟩

theorem ffw_test (m : EybMode) {q k r : ℕ} (key : q ∈ eybKeys m) (short : k ∈ eybKs)
    (pr : r.Prime) (eq : r+1 = q*k) : ffwTest m q k (eybScale m r) := by
  have same : q*k-1 = r := by omega
  rcases ffw_rows m k short q key with worst|⟨d, _, two, lt, dv⟩|good
  · have hi : eybScale m r ≤ 1000000 := by unfold eybScale; split <;> omega
    unfold ffwTest at worst ⊢
    exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add (le_refl _) hi)) (le_refl _)) worst
  · rw [same] at lt dv
    exact False.elim (Nat.not_prime_of_dvd_of_lt dv two lt pr)
  rw [same] at good
  exact good

#print axioms ffw_short
#print axioms ffw_middle
#print axioms ffw_long
#print axioms ffw_rows
#print axioms ffw_test

end FiveSeedForest
