import Jasmine41Checks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Exact Boolean rejection. If the current node survives, both continuations
must be rejected, with inclusion also rejected by an exceeded budget. -/
def jbrRun : List JbrRow → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], o, od, b0, d0, _, _, _, _, _ =>
    jbrEnd o od b0 d0
  | x::xs, o, od, b0, d0, p, q, r, s, t =>
    jbrCut x o od b0 d0 s t ||
    (jbrRun xs o od b0 d0 p q r s t &&
     (jbrOver x p q r s t ||
      jbrRun xs (o*x.wd) (od*x.w)
       (b0*x.a0) (d0*x.ad0)
       (p-x.p) (q-x.q) (r-x.r) (s-x.s) (t-x.t)))

variable {R : List JbrRow} {L : List ℕ} {h : ChvVector}
    {o od b0 d0 : ℕ} {u : ℚ} {v : ℚ}

theorem jbr_sound (table : jbrValid R L) (ok : ixbPossible L h u v)
    (I : JbrInputs o od b0 d0 u v) :
    jbrRun R o od b0 d0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = false := by
  induction R generalizing L h u v o od b0 d0 with
  | nil =>
    cases L with
    | nil => rw [jbrRun]; exact jbr_end ok I
    | cons => simp [jbrValid] at table
  | cons x xs ih =>
    cases L with
    | nil => simp [jbrValid] at table
    | cons k ks =>
      rw [jbrValid] at table
      obtain ⟨row, rows⟩ := table
      rw [jbrRun, jbr_cut row ok I, Bool.false_or]
      rcases ixb_split ok with skip|⟨fit, take⟩
      · simp only [ih rows skip I, Bool.false_and]
      have step := ih rows take (jbr_update row I)
      dsimp only [ixbSpend] at step
      rw [jbr_fits row fit, Bool.false_or, row.p, row.q, row.r, row.s, row.t, step,
        Bool.and_false]

theorem jbr_reject (table : jbrValid R hyrPaid) {G : Finset ℕ}
    (I : JbrInputs o od b0 d0 (ibsOutside h G) (ibsBinary h G))
    (test : jbrRun R o od b0 d0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = true) :
    ¬ixbRoot h G := by
  intro root
  rw [jbr_sound table root.2.2.2 I] at test
  contradiction

/-- A valid row table and verified numerical rejections at all admissible
roots suffice. The finite tables and enumeration are separate obligations. -/
theorem jbr_complete {n : ℕ} {S : Finset ℕ}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41)
    (table : jbrValid R hyrPaid)
    (tests : ∀ h : ChvVector, ibsTotal h ≤ 13 → 2 * 2^ibsBits h < 3 * chvProduct 41 h →
      ∀ G ⊆ hyrFree, ∃ o od b0 d0,
        JbrInputs o od b0 d0 (ibsOutside h G) (ibsBinary h G) ∧
        jbrRun R o od b0 d0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = true) :
    14 ≤ oddCost S (sourceForest n S 2) := by
  apply ixb_complete D large shape
  intro h G root
  obtain ⟨_, _, _, _, I, test⟩ := tests h root.1 root.2.1 G root.2.2.1
  exact jbr_reject table I test root

#print axioms jbr_sound
#print axioms jbr_reject
#print axioms jbr_complete

end FiveSeedForest
