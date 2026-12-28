import Matthiola53Checks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- A true result certifies coverage. A viable leaf must contain one
recorded mask. At a viable internal node, skipping and every affordable
inclusion must both pass. -/
def mttRun (b : Bool) (M : List (List ℕ)) :
    List MttRow → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], J, o, od, a, ad, p, _, _, _, _ =>
    mttEnd b o od a ad p || mttHit M J
  | x::xs, J, o, od, a, ad, p, q, r, s, t =>
    mttCut x o od a ad ||
    (mttRun b M xs J o od a ad p q r s t &&
     (mttOver x p q r s t ||
      mttRun b M xs (x.k::J) (o*x.wd) (od*x.w) (a*x.a) (ad*x.ad)
        (p-x.p) (q-x.q) (r-x.r) (s-x.s) (t-x.t)))

variable {b : Bool} {P G S : Finset ℕ} {R : List MttRow} {J L : List ℕ}
    {M : List (List ℕ)} {h : ChvVector} {o od a ad n : ℕ} {u v : ℚ}

theorem mtt_sound (table : mttValid R L) (ok : mrgPossible b P J L h u v)
    (I : MttInputs o od a ad u v)
    (test : mttRun b M R J o od a ad h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = true) :
    ∃ A ∈ M, A.toFinset ⊆ P := by
  induction R generalizing L J h u v o od a ad with
  | nil =>
    cases L with
    | nil =>
      rw [mttRun, mtt_end ok I, Bool.false_or] at test
      exact mtt_hit ok.1 test
    | cons => simp [mttValid] at table
  | cons x xs ih =>
    cases L with
    | nil => simp [mttValid] at table
    | cons k ks =>
      rw [mttValid] at table
      obtain ⟨row, rows⟩ := table
      rw [mttRun, mtt_cut row ok I, Bool.false_or, Bool.and_eq_true] at test
      rcases mrg_split ok with skip|⟨fit, take⟩
      · exact ih rows skip I test.1
      have step := test.2
      rw [mtt_fits row fit, Bool.false_or, row.key, row.p, row.q, row.r, row.s, row.t] at step
      exact ih rows take (mtt_update row I) step

theorem mtt_cover (table : mttValid R (lotPaidOf b)) (root : mrgRoot b P G h)
    (init : J.toFinset = G)
    (I : MttInputs o od a ad (mlwOutside b h G) (mlwBinary h G))
    (test : mttRun b M R J o od a ad h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = true) :
    ∃ A ∈ M, A.toFinset ⊆ P :=
  mtt_sound table (root.2.2.2 J init) I test

/-- The finite obligations are validity of the paid table and successful
root tests for every admissible vector and free selection. The returned
mask belongs to that same vector and avoids the original outside set. -/
theorem mtt_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2)
    (rows : ChvVector → List (List ℕ))
    (table : mttValid R (lotPaidOf b))
    (tests : ∀ h, fmtTotal h = 12 → 2 * 2^fmtBits h < 3 * chvProduct 53 h →
      ∀ G ⊆ lotFreeOf b, ∃ (J : List ℕ) (o od a ad : ℕ),
        J.toFinset = G ∧ MttInputs o od a ad (mlwOutside b h G) (mlwBinary h G) ∧
        mttRun b (rows h) R J o od a ad h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = true) :
    let h := chvVector (sourceForest n S 2) 53
    ∃ A ∈ rows h, Disjoint A.toFinset (kdnOutside n S b) := by
  apply mrg_complete D large shape cost ha rows
  intro h G P root
  obtain ⟨_, _, _, _, _, init, I, test⟩ := tests h root.1 root.2.1 G root.2.2.1
  exact mtt_cover table root init I test

#print axioms mtt_sound
#print axioms mtt_cover
#print axioms mtt_complete

end FiveSeedForest
