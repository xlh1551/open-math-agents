import GloxiniaLinks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

structure GlxFloor (x : GerRow) (L : List ℕ) : Prop where
  c : gerRep x.c x.cd (gznFloor L (gznExtra .primary 53 gzn53))
  z : gerRep x.z x.zd (gznFloor L (gznExtra .primary 79 gzn79))
  l0 : gerRep x.l0 x.ld0 (gznFloor L (ffwCredit .primary))
  u0 : gerRep x.u0 x.ud0 (gznFloor L (gznJoint .primary))
  l1 : gerRep x.l1 x.ld1 (gznFloor L (ffwCredit .secondary))
  u1 : gerRep x.u1 x.ud1 (gznFloor L (gznJoint .secondary))
  l2 : gerRep x.l2 x.ld2 (gznFloor L (ffwCredit .tertiary))
  u2 : gerRep x.u2 x.ud2 (gznFloor L (gznJoint .tertiary))

theorem glx_nil : GlxFloor glxOne [] := by
  constructor <;> simp [gerRep, glxOne, gznFloor]

theorem glx_step {x y : GerRow} {k : ℕ} {L : List ℕ}
    (nd : (k::L).Nodup) (head : GlxHead x k) (step : glxLink x y) (tail : GlxFloor y L) :
    GlxFloor x (k::L) := by
  obtain ⟨c, z, l0, u0, l1, u1, l2, u2⟩ := step
  have h0 := ger_mul head.outside head.a0
  have h1 := ger_mul head.outside head.a1
  have h2 := ger_mul head.outside head.a2
  have s : gerRep (x.wd*x.a0*1000045^x.s) (x.w*x.ad0*1000000^x.s)
      (gznExtra .primary 53 gzn53 k) := by
    rw [gznExtra, ←head.s]
    exact ger_mul h0 (ger_pow ger_rate53 x.s)
  have t : gerRep (x.wd*x.a0*1000040^x.t) (x.w*x.ad0*1000000^x.t)
      (gznExtra .primary 79 gzn79 k) := by
    rw [gznExtra, ←head.t]
    exact ger_mul h0 (ger_pow ger_rate79 x.t)
  exact ⟨glx_cons nd c s tail.c, glx_cons nd z t tail.z,
    glx_cons nd l0 head.a0 tail.l0, glx_cons nd u0 h0 tail.u0,
    glx_cons nd l1 head.a1 tail.l1, glx_cons nd u1 h1 tail.u1,
    glx_cons nd l2 head.a2 tail.l2, glx_cons nd u2 h2 tail.u2⟩

/-- Validity of the entire table and the eight initial suffix factors
follows by induction from the independent local comparisons. -/
theorem glx_valid (R : List GerRow) (L : List ℕ) (nd : L.Nodup)
    (size : R.length = L.length) (bases : ∀ z ∈ R.zip L, glxBase z.1 z.2)
    (steps : ∀ z ∈ glxPairs R, glxLink z.1 z.2) :
    gerValid R L ∧ GlxFloor (glxTop R) L := by
  induction R generalizing L with
  | nil =>
    cases L with
    | nil => exact ⟨by rw [gerValid]; trivial, glx_nil⟩
    | cons => simp at size
  | cons x xs ih =>
    cases L with
    | nil => simp at size
    | cons k ks =>
      rw [glx_pairs] at steps
      change ∀ z ∈ (x,k)::xs.zip ks, glxBase z.1 z.2 at bases
      have head := glx_head (bases (x,k) (List.mem_cons_self ..))
      have step := steps (x,glxTop xs) (List.mem_cons_self ..)
      obtain ⟨valid, tail⟩ := ih ks (List.nodup_cons.mp nd).2 (by simpa using size)
        (fun z h => bases z (List.mem_cons_of_mem _ h))
        (fun z h => steps z (List.mem_cons_of_mem _ h))
      have full := glx_step nd head step tail
      rw [gerValid]
      exact ⟨⟨⟨head.outside, head.p, head.q, head.r, head.s, head.t, full.c, full.z,
        head.a0, full.l0, full.u0, head.a1, full.l1, full.u1,
        head.a2, full.l2, full.u2⟩, valid⟩, full⟩

theorem glx_complete : gerValid glxRows fgpPaid ∧ GlxFloor (glxTop glxRows) fgpPaid :=
  glx_valid glxRows fgpPaid fgp_size.2.1 (glx_size.trans fgp_size.1.symm) glx_base glx_links

#print axioms glx_nil
#print axioms glx_step
#print axioms glx_valid
#print axioms glx_complete

end FiveSeedForest
