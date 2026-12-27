import GoldenrodFlags

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem gld_pos : 0 < gldUd ∧ 0 < gldCd ∧ 0 < gldZd := by decide +kernel

/-- Three uniform lower bounds for the primary joint price times the
initial suffix factor, before dividing by the vector-dependent scale. -/
def gldCmp (g : GldFree) (x : GerRow) : Prop :=
  gldU * (g.od*g.d0*x.ud0) ≤ g.o*g.b0*x.u0 * gldUd ∧
  gldC * (g.od*g.d0*x.cd) ≤ g.o*g.b0*x.c * gldCd ∧
  gldZ * (g.od*g.d0*x.zd) ≤ g.o*g.b0*x.z * gldZd

instance gldCmpDec (g : GldFree) (x : GerRow) : Decidable (gldCmp g x) := by
  unfold gldCmp
  infer_instance

theorem gld_cmp : ∀ g ∈ gldFlags, gldCmp g (glxTop glxRows) := by decide +kernel

theorem gld_lower {a b c d : ℕ} {x : ℚ} (bp : 0 < b) (rep : gerRep c d x)
    (le : a*d ≤ c*b) : (a:ℚ)/b ≤ x := by
  have pb : 0 < (b:ℚ) := by exact_mod_cast bp
  have pd : 0 < (d:ℚ) := by exact_mod_cast rep.1
  rw [←rep.2, div_le_div_iff₀ pb pd]
  exact_mod_cast le

theorem gld_cuts {G : Finset ℕ} (sub : G ⊆ fgpFree) :
    (gldU:ℚ)/gldUd ≤ gldOuter G * gldBinary .primary G * gznFloor fgpPaid (gznJoint .primary) ∧
    (gldC:ℚ)/gldCd ≤ gldOuter G * gldBinary .primary G * gznFloor fgpPaid (gznExtra .primary 53 gzn53) ∧
    (gldZ:ℚ)/gldZd ≤ gldOuter G * gldBinary .primary G * gznFloor fgpPaid (gznExtra .primary 79 gzn79) := by
  obtain ⟨g, hit, ok⟩ := gld_pick sub
  have rep := ger_mul ok.1 ok.2.1
  obtain ⟨u, c, z⟩ := gld_cmp g hit
  exact ⟨gld_lower gld_pos.1 (ger_mul rep glx_complete.2.u0) u,
    gld_lower gld_pos.2.1 (ger_mul rep glx_complete.2.c) c,
    gld_lower gld_pos.2.2 (ger_mul rep glx_complete.2.z) z⟩

#print axioms gld_pos
#print axioms gld_cmp
#print axioms gld_lower
#print axioms gld_cuts

end FiveSeedForest
