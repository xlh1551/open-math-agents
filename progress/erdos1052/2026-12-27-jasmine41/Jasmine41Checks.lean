import Jasmine41Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def jbrEnd (o od b0 d0 : ℕ) : Bool :=
  od.blt o || d0.blt b0

/-- A true result rules out the current node. The two capacity tests
require only the remaining 41 and 79 coordinates. -/
def jbrCut (x : JbrRow) (o od b0 d0 s t : ℕ) : Bool :=
  od.blt o ||
  (d0*x.ld0).blt (b0*x.l0) || (od*d0*x.ud0).blt (o*b0*x.u0) ||
  (od*d0*x.cd*1000045^s).blt (o*b0*x.c*1000000^s) ||
  (od*d0*x.zd*1000040^t).blt (o*b0*x.z*1000000^t)

variable {x : JbrRow} {k : ℕ} {L : List ℕ} {h : ChvVector}
    {o od b0 d0 : ℕ} {u : ℚ} {v : ℚ}

theorem jbr_end (ok : ixbPossible [] h u v)
    (I : JbrInputs o od b0 d0 u v) :
    jbrEnd o od b0 d0 = false := by
  have le : v ≤ 1 := by simpa [ixbFloor] using ixb_binary ok
  simp only [jbrEnd, jbr_one I.outside (ixb_outside ok),
    jbr_one I.primary le, Bool.false_or]

theorem jbr_cut (row : JbrRowOk x k L) (ok : ixbPossible L h u v)
    (I : JbrInputs o od b0 d0 u v) :
    jbrCut x o od b0 d0 h.2.2.2.1 h.2.2.2.2 = false := by
  have J0 := jbr_mul I.outside I.primary
  have cost41 := jbr_cmp (jbr_mul J0 row.c) (jbr_pow jbr_rate41 h.2.2.2.1) (ixb_cost41 ok)
  have cost79 := jbr_cmp (jbr_mul J0 row.z) (jbr_pow jbr_rate79 h.2.2.2.2) (ixb_cost79 ok)
  simp only [jbrCut, jbr_one I.outside (ixb_outside ok), cost41, cost79,
    jbr_one (jbr_mul I.primary row.l0) (ixb_binary ok),
    jbr_one (jbr_mul J0 row.u0) (ixb_joint ok), Bool.false_or]

#print axioms jbr_end
#print axioms jbr_cut

end FiveSeedForest
