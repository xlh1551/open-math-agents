import Hellebore41Smooth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 160000000
set_option maxRecDepth 16000

/-- Premiums in millionths for the single binary test. -/
def hlpP (s : ℕ) : ℕ :=
  if s = 11 then 28 else if s = 17 then 25 else if s = 19 then 25
  else if s = 41 then 3 else if s = 79 then 3 else 0

def hlpFactor (k s : ℕ) : ℕ := if s ∣ k then 1000000 + hlpP s else 1000000
def hlpNum (k : ℕ) : ℕ := ∏ s ∈ crlLabels 41, hlpFactor k s

/-- Clear the denominators in Ret(q) ≤ Base(k) · Y(qk−1). A larger
integer z in place of the parent coefficient strengthens this test. -/
def hlpTest (q k z : ℕ) : Prop :=
  hlpNum k * (1000000 + z) + 1000000^5 * (q*k*1000000) ≤
    hlpNum k * (q*k*1000000) + 1000000^5 * (k*hlbScale q)

instance hlpTestDec (q k z : ℕ) : Decidable (hlpTest q k z) := by
  unfold hlpTest
  infer_instance

def hlpDivs : List ℕ := [
  5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89, 97, 103, 107, 109, 127, 131, 139, 149, 151, 167,
  173, 181, 191, 223, 233, 271, 331, 379, 421, 433, 463, 499, 547, 659, 727, 811,
  829, 919, 1103, 1153, 1427, 1493, 2153, 2633, 2803, 3803, 4229, 6011, 17029]

abbrev hlpRow (k : ℕ) : Prop := ∀ q ∈ hlbKeys,
  hlpTest q k 1000000 ∨
  (∃ d ∈ hlpDivs, 2 ≤ d ∧ d < q*k-1 ∧ d ∣ q*k-1) ∨
  hlpTest q k (hlbScale (q*k-1))

theorem hlp_short : ∀ k ∈ [2,8,32,38], hlpRow k := by
  decide +kernel

theorem hlp_middle : ∀ k ∈ [44,68,128,152,158,164,176,242], hlpRow k := by
  decide +kernel

theorem hlp_long :
    ∀ k ∈ [272,374,512,578,608,632,656,704,722,836,902,968,1088,1292,1394,1496], hlpRow k := by
  decide +kernel

theorem hlp_rows : ∀ k ∈ hlbKs, hlpRow k := by
  change ∀ k ∈ ([2,8,32,38] ++ [44,68,128,152,158,164,176,242] ++
    [272,374,512,578,608,632,656,704,722,836,902,968,1088,1292,1394,1496] : List ℕ), hlpRow k
  rw [List.forall_mem_append, List.forall_mem_append]
  exact ⟨⟨hlp_short, hlp_middle⟩, hlp_long⟩

theorem hlp_test {q k r : ℕ} (key : q ∈ hlbKeys) (short : k ∈ hlbKs)
    (pr : r.Prime) (eq : r+1 = q*k) : hlpTest q k (hlbScale r) := by
  have same : q*k-1 = r := by omega
  rcases hlp_rows k short q key with worst|⟨d, _, two, lt, dv⟩|good
  · have hi : hlbScale r ≤ 1000000 := by unfold hlbScale; split <;> omega
    unfold hlpTest at worst ⊢
    exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add (le_refl _) hi)) (le_refl _)) worst
  · rw [same] at lt dv
    exact False.elim (Nat.not_prime_of_dvd_of_lt dv two lt pr)
  rw [same] at good
  exact good

#print axioms hlp_short
#print axioms hlp_middle
#print axioms hlp_long
#print axioms hlp_rows
#print axioms hlp_test

end FiveSeedForest
