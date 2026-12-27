import GeraniumChecks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Exact Boolean rejection. If the current node survives, both continuations
must be rejected, with inclusion also rejected by an exceeded budget. -/
def gerRun : List GerRow → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], o, od, b0, d0, b1, d1, b2, d2, _, _, _, _, _ =>
    gerEnd o od b0 d0 b1 d1 b2 d2
  | x::xs, o, od, b0, d0, b1, d1, b2, d2, p, q, r, s, t =>
    gerCut x o od b0 d0 b1 d1 b2 d2 s t ||
    (gerRun xs o od b0 d0 b1 d1 b2 d2 p q r s t &&
     (gerOver x p q r s t ||
      gerRun xs (o*x.wd) (od*x.w)
       (b0*x.a0) (d0*x.ad0) (b1*x.a1) (d1*x.ad1) (b2*x.a2) (d2*x.ad2)
       (p-x.p) (q-x.q) (r-x.r) (s-x.s) (t-x.t)))

variable {R : List GerRow} {L : List ℕ} {h : ChvVector}
    {o od b0 d0 b1 d1 b2 d2 : ℕ} {u : ℚ} {v : EybMode → ℚ}

theorem ger_sound (table : gerValid R L) (ok : gznPossible L h u v)
    (I : GerInputs o od b0 d0 b1 d1 b2 d2 u v) :
    gerRun R o od b0 d0 b1 d1 b2 d2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = false := by
  induction R generalizing L h u v o od b0 d0 b1 d1 b2 d2 with
  | nil =>
    cases L with
    | nil => rw [gerRun]; exact ger_end ok I
    | cons => simp [gerValid] at table
  | cons x xs ih =>
    cases L with
    | nil => simp [gerValid] at table
    | cons k ks =>
      rw [gerValid] at table
      obtain ⟨row, rows⟩ := table
      rw [gerRun, ger_cut row ok I, Bool.false_or]
      rcases gzn_split ok with skip|⟨fit, take⟩
      · simp only [ih rows skip I, Bool.false_and]
      have step := ih rows take (ger_update row I)
      dsimp only [gznSpend] at step
      rw [ger_fits row fit, Bool.false_or, row.p, row.q, row.r, row.s, row.t, step,
        Bool.and_false]

theorem ger_reject (table : gerValid R fgpPaid) {G : Finset ℕ}
    (I : GerInputs o od b0 d0 b1 d1 b2 d2 (fmtOutside h G) (fun j => fmtBinary j h G))
    (test : gerRun R o od b0 d0 b1 d1 b2 d2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = true) :
    ¬gznRoot h G := by
  intro root
  rw [ger_sound table root.2.2.2 I] at test
  contradiction

/-- A valid row table and verified numerical rejections at all admissible
roots suffice. The finite tables and enumeration are separate obligations. -/
theorem ger_complete {n : ℕ} {S : Finset ℕ}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ne : n.factorization 11 ≠ 2) (bad : ¬4 ∣ n.factorization 11)
    (table : gerValid R fgpPaid)
    (tests : ∀ h : ChvVector, fmtTotal h ≤ 22 → 2 * 2^fmtBits h < 3 * chvProduct 53 h →
      ∀ G ⊆ fgpFree, ∃ o od b0 d0 b1 d1 b2 d2,
        GerInputs o od b0 d0 b1 d1 b2 d2 (fmtOutside h G) (fun j => fmtBinary j h G) ∧
        gerRun R o od b0 d0 b1 d1 b2 d2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = true) :
    23 ≤ oddCost S (sourceForest n S 2) := by
  apply gzn_complete D large shape ne bad
  intro h G root
  obtain ⟨_, _, _, _, _, _, _, _, I, test⟩ := tests h root.1 root.2.1 G root.2.2.1
  exact ger_reject table I test root

#print axioms ger_sound
#print axioms ger_reject
#print axioms ger_complete

end FiveSeedForest
