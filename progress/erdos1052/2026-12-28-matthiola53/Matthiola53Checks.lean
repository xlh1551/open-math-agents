import Matthiola53Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Check containment only at the leaves. An empty table cannot cover
a feasible selection. -/
def mttHit (M : List (List ℕ)) (J : List ℕ) : Bool :=
  M.any (fun A => A.all (fun k => J.contains k))

def mttEnd (b : Bool) (o od a ad p : ℕ) : Bool :=
  od.blt o || ad.blt a || (b && Nat.blt 0 p)

def mttCut (x : MttRow) (o od a ad : ℕ) : Bool :=
  od.blt o || (ad*x.ld).blt (a*x.l) || (od*ad*x.ud).blt (o*a*x.u)

variable {b : Bool} {P : Finset ℕ} {x : MttRow} {k : ℕ} {J L : List ℕ}
    {M : List (List ℕ)} {h : ChvVector} {o od a ad : ℕ} {u v : ℚ}

theorem mtt_hit (sub : J.toFinset ⊆ P) (test : mttHit M J = true) :
    ∃ A ∈ M, A.toFinset ⊆ P := by
  obtain ⟨A, hit, all⟩ := List.any_eq_true.mp test
  refine ⟨A, hit, ?_⟩
  intro p pm
  exact sub (List.mem_toFinset.mpr
    (List.contains_iff_mem.mp (List.all_eq_true.mp all p (List.mem_toFinset.mp pm))))

theorem mtt_end (ok : mrgPossible b P J [] h u v)
    (I : MttInputs o od a ad u v) :
    mttEnd b o od a ad h.1 = false := by
  obtain ⟨_, out, bin, low⟩ := mrg_leaf ok
  have zero : (b && Nat.blt 0 h.1) = false := by
    cases b with
    | false => rfl
    | true => rw [low rfl]; rfl
  simp only [mttEnd, ger_one I.outside out, ger_one I.binary bin, zero, Bool.false_or]

theorem mtt_cut (row : MttRowOk x k L) (ok : mrgPossible b P J L h u v)
    (I : MttInputs o od a ad u v) :
    mttCut x o od a ad = false := by
  have joint := ger_mul I.outside I.binary
  simp only [mttCut, ger_one I.outside (mrg_outside ok),
    ger_one (ger_mul I.binary row.l) (mrg_binary ok),
    ger_one (ger_mul joint row.u) (mrg_joint ok), Bool.false_or]

#print axioms mtt_hit
#print axioms mtt_end
#print axioms mtt_cut

end FiveSeedForest
