import GloxiniaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- A single integer identity for n/d = min(1,a/b) · u/v. -/
abbrev glxExtend (n d a b u v : ℕ) : Prop :=
  0 < d ∧ n * (b*v) = min a b * u * d

def glxLink (x y : GerRow) : Prop :=
  glxExtend x.c x.cd (x.wd*x.a0*1000045^x.s) (x.w*x.ad0*1000000^x.s) y.c y.cd ∧
  glxExtend x.z x.zd (x.wd*x.a0*1000040^x.t) (x.w*x.ad0*1000000^x.t) y.z y.zd ∧
  glxExtend x.l0 x.ld0 x.a0 x.ad0 y.l0 y.ld0 ∧
  glxExtend x.u0 x.ud0 (x.wd*x.a0) (x.w*x.ad0) y.u0 y.ud0 ∧
  glxExtend x.l1 x.ld1 x.a1 x.ad1 y.l1 y.ld1 ∧
  glxExtend x.u1 x.ud1 (x.wd*x.a1) (x.w*x.ad1) y.u1 y.ud1 ∧
  glxExtend x.l2 x.ld2 x.a2 x.ad2 y.l2 y.ld2 ∧
  glxExtend x.u2 x.ud2 (x.wd*x.a2) (x.w*x.ad2) y.u2 y.ud2

instance glxLinkDec (x y : GerRow) : Decidable (glxLink x y) := by
  unfold glxLink
  infer_instance

def glxOne : GerRow := ⟨1,1,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1⟩
def glxTop (R : List GerRow) : GerRow := R.headD glxOne
def glxPairs (R : List GerRow) := R.zip (R.tail ++ [glxOne])

theorem glx_links : ∀ z ∈ glxPairs glxRows, glxLink z.1 z.2 := by decide +kernel

theorem glx_pairs (x : GerRow) (R : List GerRow) :
    glxPairs (x::R) = (x,glxTop R) :: glxPairs R := by
  cases R <;> rfl

theorem glx_min {a b : ℕ} {x : ℚ} (hx : gerRep a b x) :
    gerRep (min a b) b (min 1 x) := by
  have bp : (0:ℚ) < b := by exact_mod_cast hx.1
  refine ⟨hx.1, ?_⟩
  by_cases le : a ≤ b
  · have small : x ≤ 1 := hx.2.ge.trans ((div_le_one bp).mpr (by exact_mod_cast le))
    rw [min_eq_left le, min_eq_right small, hx.2]
  have ge := le_of_not_ge le
  have big : 1 ≤ x := ((one_le_div bp).mpr (by exact_mod_cast ge : (b:ℚ) ≤ a)).trans hx.2.le
  rw [min_eq_right ge, div_self bp.ne', min_eq_left big]

theorem glx_extend {n d a b u v : ℕ} {x y : ℚ} (step : glxExtend n d a b u v)
    (hx : gerRep a b x) (hy : gerRep u v y) : gerRep n d (min 1 x * y) := by
  have z := ger_mul (glx_min hx) hy
  have dp : (0:ℚ) < d := by exact_mod_cast step.1
  have bp : (0:ℚ) < (↑(b*v) : ℚ) := by exact_mod_cast z.1
  refine ⟨step.1, ?_⟩
  rw [←z.2, div_eq_div_iff dp.ne' bp.ne']
  exact_mod_cast step.2

theorem glx_cons {n d a b u v k : ℕ} {f : ℕ → ℚ} {L : List ℕ} (nd : (k::L).Nodup)
    (step : glxExtend n d a b u v) (hx : gerRep a b (f k)) (hy : gerRep u v (gznFloor L f)) :
    gerRep n d (gznFloor (k::L) f) := by
  rw [gzn_floor_cons nd]
  exact glx_extend step hx hy

#print axioms glx_links
#print axioms glx_pairs
#print axioms glx_min
#print axioms glx_extend
#print axioms glx_cons

end FiveSeedForest
