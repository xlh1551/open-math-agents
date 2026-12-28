import Lilac53Smooth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 160000000
set_option maxRecDepth 16000

/-- Premiums in millionths for the single binary test. -/
def llpP (s : ℕ) : ℕ :=
  if s = 11 then 28 else if s = 17 then 25 else if s = 19 then 25
  else if s = 53 then 3 else if s = 79 then 3 else 0

def llpFactor (k s : ℕ) : ℕ := if s ∣ k then 1000000 + llpP s else 1000000
def llpNum (k : ℕ) : ℕ := ∏ s ∈ crlLabels 53, llpFactor k s

/-- Clear the denominators in Ret(q) ≤ Base(k) · Y(qk−1). A larger
integer z in place of the parent coefficient strengthens this test. -/
def llpTest (q k z : ℕ) : Prop :=
  llpNum k * (1000000 + z) + 1000000^5 * (q*k*1000000) ≤
    llpNum k * (q*k*1000000) + 1000000^5 * (k*llbScale q)

instance llpTestDec (q k z : ℕ) : Decidable (llpTest q k z) := by
  unfold llpTest
  infer_instance

def llpDivs : List ℕ := [
  5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67,
  71, 73, 79, 83, 89, 97, 103, 107, 109, 127, 131, 139, 149, 167, 173, 181,
  191, 211, 223, 233, 263, 271, 283, 331, 379, 421, 433, 463, 499, 547, 659, 811,
  829, 1153, 1427, 1493, 2003, 2633, 3407, 3803, 6011, 7589, 17029]

abbrev llpRow (k : ℕ) : Prop := ∀ q ∈ llbKeys,
  llpTest q k 1000000 ∨
  (∃ d ∈ llpDivs, 2 ≤ d ∧ d < q*k-1 ∧ d ∣ q*k-1) ∨
  llpTest q k (llbScale (q*k-1))

theorem llp_short : ∀ k ∈ [2,8,32,38], llpRow k := by
  decide +kernel

theorem llp_middle : ∀ k ∈ [44,68,128,152,158,176,212,242], llpRow k := by
  decide +kernel

theorem llp_long :
    ∀ k ∈ [272,374,512,578,608,632,704,722,836,848,968,1088,1166,1292,1496,1802], llpRow k := by
  decide +kernel

theorem llp_rows : ∀ k ∈ eybKs, llpRow k := by
  change ∀ k ∈ ([2,8,32,38] ++ [44,68,128,152,158,176,212,242] ++
    [272,374,512,578,608,632,704,722,836,848,968,1088,1166,1292,1496,1802] : List ℕ), llpRow k
  rw [List.forall_mem_append, List.forall_mem_append]
  exact ⟨⟨llp_short, llp_middle⟩, llp_long⟩

theorem llp_test {q k r : ℕ} (key : q ∈ llbKeys) (short : k ∈ eybKs)
    (pr : r.Prime) (eq : r+1 = q*k) : llpTest q k (llbScale r) := by
  have same : q*k-1 = r := by omega
  rcases llp_rows k short q key with worst|⟨d, _, two, lt, dv⟩|good
  · have hi : llbScale r ≤ 1000000 := by unfold llbScale; split <;> omega
    unfold llpTest at worst ⊢
    exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add (le_refl _) hi)) (le_refl _)) worst
  · rw [same] at lt dv
    exact False.elim (Nat.not_prime_of_dvd_of_lt dv two lt pr)
  rw [same] at good
  exact good

#print axioms llp_short
#print axioms llp_middle
#print axioms llp_long
#print axioms llp_rows
#print axioms llp_test

end FiveSeedForest
