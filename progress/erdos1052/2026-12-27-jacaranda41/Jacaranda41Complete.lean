import Jacaranda41Links

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

structure JrcFloor (x : JbrRow) (L : List ℕ) : Prop where
  c : jbrRep x.c x.cd (ixbFloor L (ixbExtra 41 ixb41))
  z : jbrRep x.z x.zd (ixbFloor L (ixbExtra 79 ixb79))
  l0 : jbrRep x.l0 x.ld0 (ixbFloor L hlpCredit)
  u0 : jbrRep x.u0 x.ud0 (ixbFloor L ixbJoint)

theorem jrc_nil : JrcFloor jrcOne [] := by
  constructor <;> simp [jbrRep, jrcOne, ixbFloor]

theorem jrc_step {x y : JbrRow} {k : ℕ} {L : List ℕ}
    (nd : (k::L).Nodup) (head : JrcHead x k) (step : jrcLink x y) (tail : JrcFloor y L) :
    JrcFloor x (k::L) := by
  obtain ⟨c, z, l0, u0⟩ := step
  have h0 := jbr_mul head.outside head.a0
  have s : jbrRep (x.wd*x.a0*1000045^x.s) (x.w*x.ad0*1000000^x.s)
      (ixbExtra 41 ixb41 k) := by
    rw [ixbExtra, ←head.s]
    exact jbr_mul h0 (jbr_pow jbr_rate41 x.s)
  have t : jbrRep (x.wd*x.a0*1000040^x.t) (x.w*x.ad0*1000000^x.t)
      (ixbExtra 79 ixb79 k) := by
    rw [ixbExtra, ←head.t]
    exact jbr_mul h0 (jbr_pow jbr_rate79 x.t)
  exact ⟨jrc_cons nd c s tail.c, jrc_cons nd z t tail.z,
    jrc_cons nd l0 head.a0 tail.l0, jrc_cons nd u0 h0 tail.u0⟩

/-- Validity of the entire table and the four initial suffix factors
follows by induction from the independent local comparisons. -/
theorem jrc_valid (R : List JbrRow) (L : List ℕ) (nd : L.Nodup)
    (size : R.length = L.length) (bases : ∀ z ∈ R.zip L, jrcBase z.1 z.2)
    (steps : ∀ z ∈ jrcPairs R, jrcLink z.1 z.2) :
    jbrValid R L ∧ JrcFloor (jrcTop R) L := by
  induction R generalizing L with
  | nil =>
    cases L with
    | nil => exact ⟨by rw [jbrValid]; trivial, jrc_nil⟩
    | cons => simp at size
  | cons x xs ih =>
    cases L with
    | nil => simp at size
    | cons k ks =>
      rw [jrc_pairs] at steps
      change ∀ z ∈ (x,k)::xs.zip ks, jrcBase z.1 z.2 at bases
      have head := jrc_head (bases (x,k) (List.mem_cons_self ..))
      have step := steps (x,jrcTop xs) (List.mem_cons_self ..)
      obtain ⟨valid, tail⟩ := ih ks (List.nodup_cons.mp nd).2 (by simpa using size)
        (fun z h => bases z (List.mem_cons_of_mem _ h))
        (fun z h => steps z (List.mem_cons_of_mem _ h))
      have full := jrc_step nd head step tail
      rw [jbrValid]
      exact ⟨⟨⟨head.outside, head.p, head.q, head.r, head.s, head.t, full.c, full.z,
        head.a0, full.l0, full.u0⟩, valid⟩, full⟩

theorem jrc_complete : jbrValid jrcRows hyrPaid ∧ JrcFloor (jrcTop jrcRows) hyrPaid :=
  jrc_valid jrcRows hyrPaid hyr_size.2.1 (jrc_size.trans hyr_size.1.symm) jrc_base jrc_links

#print axioms jrc_nil
#print axioms jrc_step
#print axioms jrc_valid
#print axioms jrc_complete

end FiveSeedForest
