import GeraniumRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def gerEnd (o od b0 d0 b1 d1 b2 d2 : ℕ) : Bool :=
  od.blt o || d0.blt b0 || d1.blt b1 || d2.blt b2

/-- A true result rules out the current node. The two capacity tests
require only the remaining 53 and 79 coordinates. -/
def gerCut (x : GerRow) (o od b0 d0 b1 d1 b2 d2 s t : ℕ) : Bool :=
  od.blt o ||
  (d0*x.ld0).blt (b0*x.l0) || (od*d0*x.ud0).blt (o*b0*x.u0) ||
  (od*d0*x.cd*1000045^s).blt (o*b0*x.c*1000000^s) ||
  (od*d0*x.zd*1000040^t).blt (o*b0*x.z*1000000^t) ||
  (d1*x.ld1).blt (b1*x.l1) || (od*d1*x.ud1).blt (o*b1*x.u1) ||
  (d2*x.ld2).blt (b2*x.l2) || (od*d2*x.ud2).blt (o*b2*x.u2)

variable {x : GerRow} {k : ℕ} {L : List ℕ} {h : ChvVector}
    {o od b0 d0 b1 d1 b2 d2 : ℕ} {u : ℚ} {v : EybMode → ℚ}

theorem ger_end (ok : gznPossible [] h u v)
    (I : GerInputs o od b0 d0 b1 d1 b2 d2 u v) :
    gerEnd o od b0 d0 b1 d1 b2 d2 = false := by
  have le (j : EybMode) : v j ≤ 1 := by
    simpa [gznFloor] using gzn_binary ok j
  simp only [gerEnd, ger_one I.outside (gzn_outside ok),
    ger_one I.primary (le .primary), ger_one I.secondary (le .secondary),
    ger_one I.tertiary (le .tertiary), Bool.false_or]

theorem ger_cut (row : GerRowOk x k L) (ok : gznPossible L h u v)
    (I : GerInputs o od b0 d0 b1 d1 b2 d2 u v) :
    gerCut x o od b0 d0 b1 d1 b2 d2 h.2.2.2.1 h.2.2.2.2 = false := by
  have J0 := ger_mul I.outside I.primary
  have J1 := ger_mul I.outside I.secondary
  have J2 := ger_mul I.outside I.tertiary
  have cost53 := ger_cmp (ger_mul J0 row.c) (ger_pow ger_rate53 h.2.2.2.1) (gzn_cost53 ok)
  have cost79 := ger_cmp (ger_mul J0 row.z) (ger_pow ger_rate79 h.2.2.2.2) (gzn_cost79 ok)
  simp only [gerCut, ger_one I.outside (gzn_outside ok), cost53, cost79,
    ger_one (ger_mul I.primary row.l0) (gzn_binary ok .primary),
    ger_one (ger_mul J0 row.u0) (gzn_joint ok .primary),
    ger_one (ger_mul I.secondary row.l1) (gzn_binary ok .secondary),
    ger_one (ger_mul J1 row.u1) (gzn_joint ok .secondary),
    ger_one (ger_mul I.tertiary row.l2) (gzn_binary ok .tertiary),
    ger_one (ger_mul J2 row.u2) (gzn_joint ok .tertiary), Bool.false_or]

#print axioms ger_end
#print axioms ger_cut

end FiveSeedForest
