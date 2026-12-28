import Meadowsweet53Links

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Local fraction equalities determine the true floors by induction
from the empty suffix. The zip and length tests also fix the key order. -/
theorem msw_valid (R : List MttRow) (L : List ℕ) (nd : L.Nodup)
    (size : R.length = L.length) (bases : ∀ z ∈ R.zip L, mswBase z.1 z.2)
    (steps : ∀ z ∈ mswPairs R, mswLink z.1 z.2) :
    mttValid R L ∧ MswFloor (mswTop R) L := by
  induction R generalizing L with
  | nil =>
    cases L with
    | nil => exact ⟨by rw [mttValid]; trivial, msw_nil⟩
    | cons => simp at size
  | cons x xs ih =>
    cases L with
    | nil => simp at size
    | cons k ks =>
      rw [msw_pairs] at steps
      change ∀ z ∈ (x,k)::xs.zip ks, mswBase z.1 z.2 at bases
      have head := msw_head (bases (x,k) (List.mem_cons_self ..))
      have step := steps (x,mswTop xs) (List.mem_cons_self ..)
      obtain ⟨valid, tail⟩ := ih ks (List.nodup_cons.mp nd).2 (by simpa using size)
        (fun z h => bases z (List.mem_cons_of_mem _ h))
        (fun z h => steps z (List.mem_cons_of_mem _ h))
      have full := msw_step nd head step tail
      rw [mttValid]
      exact ⟨⟨⟨head.key, head.outside, head.p, head.q, head.r, head.s, head.t,
        head.a, full.l, full.u⟩, valid⟩, full⟩

theorem msw_complete (b : Bool) : mttValid (mswRows b) (lotPaidOf b) :=
  (msw_valid (mswRows b) (lotPaidOf b) (lot_size b).2.1
    (msw_size b) (msw_base b) (msw_links b)).1

#print axioms msw_valid
#print axioms msw_complete

end FiveSeedForest
