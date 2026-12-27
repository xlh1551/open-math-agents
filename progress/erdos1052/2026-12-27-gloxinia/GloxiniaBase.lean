import GloxiniaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

abbrev glxVal (k p e : ℕ) : Prop := p^e ∣ k+1 ∧ ¬p^(e+1) ∣ k+1

def glxDebit (j : EybMode) (x : GerRow) : ℚ :=
  ffwRate j 11^x.p * (ffwRate j 17^x.q * (ffwRate j 19^x.r *
    (ffwRate j 53^x.s * ffwRate j 79^x.t)))

instance glxRepDec (a b : ℕ) (u : ℚ) : Decidable (gerRep a b u) := by
  unfold gerRep
  infer_instance

def glxBase (x : GerRow) (k : ℕ) : Prop :=
  gerRep x.wd x.w (1/flbW k) ∧
  glxVal k 11 x.p ∧ glxVal k 17 x.q ∧ glxVal k 19 x.r ∧
  glxVal k 53 x.s ∧ glxVal k 79 x.t ∧
  gerRep x.a0 x.ad0 (eybY .primary k * glxDebit .primary x) ∧
  gerRep x.a1 x.ad1 (eybY .secondary k * glxDebit .secondary x) ∧
  gerRep x.a2 x.ad2 (eybY .tertiary k * glxDebit .tertiary x)

instance glxBaseDec (x : GerRow) (k : ℕ) : Decidable (glxBase x k) := by
  unfold glxBase
  infer_instance

theorem glx_base : ∀ z ∈ glxRows.zip fgpPaid, glxBase z.1 z.2 := by decide +kernel

theorem glx_val {k p e : ℕ} (pr : p.Prime) (h : glxVal k p e) :
    e = (k+1).factorization p := by
  have le (v : ℕ) : p^v ∣ k+1 ↔ v ≤ (k+1).factorization p :=
    pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)
  exact Nat.le_antisymm ((le e).mp h.1)
    (Nat.le_of_not_gt fun hi => h.2 ((le (e+1)).mpr hi))

structure GlxHead (x : GerRow) (k : ℕ) : Prop where
  outside : gerRep x.wd x.w (1/flbW k)
  p : x.p = (k+1).factorization 11
  q : x.q = (k+1).factorization 17
  r : x.r = (k+1).factorization 19
  s : x.s = (k+1).factorization 53
  t : x.t = (k+1).factorization 79
  a0 : gerRep x.a0 x.ad0 (ffwCredit .primary k)
  a1 : gerRep x.a1 x.ad1 (ffwCredit .secondary k)
  a2 : gerRep x.a2 x.ad2 (ffwCredit .tertiary k)

theorem glx_head {x : GerRow} {k : ℕ} (h : glxBase x k) : GlxHead x k := by
  obtain ⟨w, h11, h17, h19, h53, h79, a, b, c⟩ := h
  have p := glx_val (by decide) h11
  have q := glx_val (by decide) h17
  have r := glx_val (by decide) h19
  have s := glx_val (by decide) h53
  have t := glx_val (by decide) h79
  have same (j : EybMode) : glxDebit j x = ffwDebit j k := by
    simp [glxDebit, ffwDebit, crlLabels, p, q, r, s, t]
  rw [same] at a b c
  exact ⟨w, p, q, r, s, t, a, b, c⟩

#print axioms glx_base
#print axioms glx_val
#print axioms glx_head

end FiveSeedForest
