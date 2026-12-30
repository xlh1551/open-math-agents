import Adonis53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

/-- h counts all remaining ordinary primes exactly. k counts only a
guaranteed minimum of roots. The list J contains the available children. -/
def ord53State (n : ℕ) (S Y : Finset ℕ) (L j h k x y : ℕ) (J : List ℕ) : Prop :=
  (kdnOutside n S false \ Y).card = h ∧ k ≤ (adoRoots n S \ Y).card ∧
    ∃ r, gerRep x y r ∧ nerTail false 60 (kdnOutside n S false) Y L j r J.toFinset

/-- A necessary root test suffices. A false positive merely weakens
the lower bound by one. -/
def ord53Next (k p : ℕ) : ℕ :=
  if 2^24 < p ∧ p%3072 = 1 then k-1 else k

variable {n L j h k x y p lo top : ℕ} {S Y : Finset ℕ} {J : List ℕ}

theorem ord53_erase (T Y : Finset ℕ) (p : ℕ) :
    T \ insert p Y = (T \ Y).erase p := by
  ext q
  simp only [mem_sdiff, mem_insert, mem_erase]
  tauto

theorem ord53_roots (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (bound : k ≤ (adoRoots n S \ Y).card) (p : ℕ) :
    ord53Next k p ≤ (adoRoots n S \ insert p Y).card := by
  rw [ord53_erase]
  by_cases old : p ∈ adoRoots n S \ Y
  · have rm := (mem_sdiff.mp old).1
    have high := (ado_root_mem D large cost at60 rm).2
    obtain ⟨m, hit⟩ := mem_filter.mp rm
    have stride := (yrr_root D large (scl_equality D large cost).1
      (((trx_complete D large cost).2 at60).1) m hit).1
    have eligible : 2^24 < p ∧ p%3072 = 1 := ⟨high, by omega⟩
    have count := card_erase_add_one old
    rw [ord53Next, if_pos eligible]
    omega
  rw [erase_eq_of_notMem old, ord53Next]
  split <;> omega

/-- A terminal selection from the small-prime search gives a valid
initial state. Its exact remaining ordinary count lies in [k,j]. -/
theorem ord53_initial {finish : NglFinish} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : k ≤ (adoRoots n S).card) (reached : zzpReached finish (kdnOutside n S false)) :
    ∃ j x y J h, k ≤ h ∧ h ≤ j ∧ ord53State n S (adoPrefix n S) 58000 j h k x y J ∧
      finish j x y J = true := by
  obtain ⟨j, x, y, J, r, price, tail, test⟩ := reached
  have sub : adoRoots n S ⊆ adoRest n S := fun _ qm => (ado_root_mem D large cost at60 qm).1
  have left : adoRoots n S ⊆ adoRoots n S \ adoPrefix n S := fun _ qm =>
    mem_sdiff.mpr ⟨qm, (mem_sdiff.mp (sub qm)).2⟩
  exact ⟨j, x, y, J, (adoRest n S).card, many.trans (card_le_card sub),
    (ado_budget D large cost at60 tail).1,
    ⟨rfl, many.trans (card_le_card left), r, price, tail⟩, test⟩

/-- The least remaining prime has all its ordinary children available
in J. Paying for its shift leaves at least one unit for each of the
other h-1 primes. The child state keeps the unreduced price. -/
theorem ord53_step (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : ord53State n S Y L j h k x y J) (pm : p ∈ kdnOutside n S false \ Y)
    (least : ∀ q ∈ kdnOutside n S false \ Y, p ≤ q)
    (bottom : lo ≤ p) (upper : p+1 ≤ top) :
    orrStep (kdnOutside n S false) Y J.toFinset S lo top (j-h+1) p ∧
      ord53State n S (insert p Y) (p+1) (j-branchCost p) (h-1)
        (ord53Next k p) (x*p) (y*(p+1)) (orrFree p J) := by
  obtain ⟨size, roots, r, price, tail⟩ := state
  obtain ⟨member, miss⟩ := mem_sdiff.mp pm
  obtain ⟨po, away⟩ := mem_sdiff.mp (mem_sdiff.mp member).1
  obtain ⟨_, prime, res⟩ := crl_plain D po away
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large (scl_equality D large cost).1
    (cost.le.trans (by decide : 13 ≤ 22)) ha
  have one : 1 ≤ branchCost p := by
    apply (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mp
    rw [pow_one]
    omega
  have count : (kdnOutside n S false \ insert p Y).card + 1 = h := by
    rw [ord53_erase, card_erase_add_one pm, size]
  have paid := kdn_budget D hb (insert_subset member tail.1)
  have spent := tail.2.2.2.1
  change (∑ q ∈ insert p Y, branchCost q) +
    (5 + (kdnOutside n S false \ insert p Y).card) ≤ kdnM n S at paid
  change (∑ q ∈ Y, branchCost q) + 5 + j = 60 at spent
  rw [sum_insert miss] at paid
  have fit : branchCost p ≤ j := by omega
  have cap : branchCost p ≤ j-h+1 := by omega
  have sep : nerSep (kdnOutside n S false) := fun _ a _ b _ c => lvd_unique D a b c
  have next := ner_next sep tail pm least fit
  rw [←orr_free] at next
  refine ⟨⟨pm, least, bottom, upper, prime, res, one, cap, ?_⟩,
    ⟨by omega, ord53_roots D large cost at60 roots p, _, nmx_update price p, next⟩⟩
  intro q qm
  by_cases two : q = 2
  · exact mem_insert.mpr (Or.inl two)
  apply mem_insert_of_mem
  by_cases sm : q ∈ S
  · exact mem_union.mpr (Or.inl sm)
  have dv := Nat.dvd_of_mem_primeFactors qm
  have ym := (kdn_child D ha hb pm least (Nat.prime_of_mem_primeFactors qm) two sm dv).1
  exact mem_union.mpr (Or.inr (tail.2.2.1.2 p pm q ym dv))

#print axioms ord53_erase
#print axioms ord53_roots
#print axioms ord53_initial
#print axioms ord53_step

end FiveSeedForest
