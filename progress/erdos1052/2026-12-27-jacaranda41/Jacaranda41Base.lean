import Jacaranda41Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

abbrev jrcVal (k p e : ℕ) : Prop := p^e ∣ k+1 ∧ ¬p^(e+1) ∣ k+1

def jrcDebit (x : JbrRow) : ℚ :=
  hlpRate 11^x.p * (hlpRate 17^x.q * (hlpRate 19^x.r *
    (hlpRate 41^x.s * hlpRate 79^x.t)))

instance jrcRepDec (a b : ℕ) (u : ℚ) : Decidable (jbrRep a b u) := by
  unfold jbrRep
  infer_instance

def jrcBase (x : JbrRow) (k : ℕ) : Prop :=
  jbrRep x.wd x.w (1/hbwW k) ∧
  jrcVal k 11 x.p ∧ jrcVal k 17 x.q ∧ jrcVal k 19 x.r ∧
  jrcVal k 41 x.s ∧ jrcVal k 79 x.t ∧
  jbrRep x.a0 x.ad0 (hlbY k * jrcDebit x)

instance jrcBaseDec (x : JbrRow) (k : ℕ) : Decidable (jrcBase x k) := by
  unfold jrcBase
  infer_instance

theorem jrc_base : ∀ z ∈ jrcRows.zip hyrPaid, jrcBase z.1 z.2 := by decide +kernel

theorem jrc_val {k p e : ℕ} (pr : p.Prime) (h : jrcVal k p e) :
    e = (k+1).factorization p := by
  have le (v : ℕ) : p^v ∣ k+1 ↔ v ≤ (k+1).factorization p :=
    pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)
  exact Nat.le_antisymm ((le e).mp h.1)
    (Nat.le_of_not_gt fun hi => h.2 ((le (e+1)).mpr hi))

structure JrcHead (x : JbrRow) (k : ℕ) : Prop where
  outside : jbrRep x.wd x.w (1/hbwW k)
  p : x.p = (k+1).factorization 11
  q : x.q = (k+1).factorization 17
  r : x.r = (k+1).factorization 19
  s : x.s = (k+1).factorization 41
  t : x.t = (k+1).factorization 79
  a0 : jbrRep x.a0 x.ad0 (hlpCredit k)

theorem jrc_head {x : JbrRow} {k : ℕ} (h : jrcBase x k) : JrcHead x k := by
  obtain ⟨w, h11, h17, h19, h41, h79, a⟩ := h
  have p := jrc_val (by decide) h11
  have q := jrc_val (by decide) h17
  have r := jrc_val (by decide) h19
  have s := jrc_val (by decide) h41
  have t := jrc_val (by decide) h79
  have same : jrcDebit x = hlpDebit k := by
    simp [jrcDebit, hlpDebit, crlLabels, p, q, r, s, t]
  rw [same] at a
  exact ⟨w, p, q, r, s, t, a⟩

#print axioms jrc_base
#print axioms jrc_val
#print axioms jrc_head

end FiveSeedForest
