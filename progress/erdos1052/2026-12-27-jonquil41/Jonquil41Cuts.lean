import Jonquil41Flags

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem jct_pos : 0 < jctUd ∧ 0 < jctCd ∧ 0 < jctZd := by decide +kernel

/-- Three uniform lower bounds for the primary joint price times the
initial suffix factor, before dividing by the vector-dependent scale. -/
def jctCmp (g : JctFree) (x : JbrRow) : Prop :=
  jctU * (g.od*g.d0*x.ud0) ≤ g.o*g.b0*x.u0 * jctUd ∧
  jctC * (g.od*g.d0*x.cd) ≤ g.o*g.b0*x.c * jctCd ∧
  jctZ * (g.od*g.d0*x.zd) ≤ g.o*g.b0*x.z * jctZd

instance jctCmpDec (g : JctFree) (x : JbrRow) : Decidable (jctCmp g x) := by
  unfold jctCmp
  infer_instance

theorem jct_cmp : ∀ g ∈ jctFlags, jctCmp g (jrcTop jrcRows) := by decide +kernel

theorem jct_lower {a b c d : ℕ} {x : ℚ} (bp : 0 < b) (rep : jbrRep c d x)
    (le : a*d ≤ c*b) : (a:ℚ)/b ≤ x := by
  have pb : 0 < (b:ℚ) := by exact_mod_cast bp
  have pd : 0 < (d:ℚ) := by exact_mod_cast rep.1
  rw [←rep.2, div_le_div_iff₀ pb pd]
  exact_mod_cast le

theorem jct_cuts {G : Finset ℕ} (sub : G ⊆ hyrFree) :
    (jctU:ℚ)/jctUd ≤ jctOuter G * jctBinary G * ixbFloor hyrPaid ixbJoint ∧
    (jctC:ℚ)/jctCd ≤ jctOuter G * jctBinary G * ixbFloor hyrPaid (ixbExtra 41 ixb41) ∧
    (jctZ:ℚ)/jctZd ≤ jctOuter G * jctBinary G * ixbFloor hyrPaid (ixbExtra 79 ixb79) := by
  obtain ⟨g, hit, ok⟩ := jct_pick sub
  have rep := jbr_mul ok.1 ok.2
  obtain ⟨u, c, z⟩ := jct_cmp g hit
  exact ⟨jct_lower jct_pos.1 (jbr_mul rep jrc_complete.2.u0) u,
    jct_lower jct_pos.2.1 (jbr_mul rep jrc_complete.2.c) c,
    jct_lower jct_pos.2.2 (jbr_mul rep jrc_complete.2.z) z⟩

#print axioms jct_pos
#print axioms jct_cmp
#print axioms jct_lower
#print axioms jct_cuts

end FiveSeedForest
