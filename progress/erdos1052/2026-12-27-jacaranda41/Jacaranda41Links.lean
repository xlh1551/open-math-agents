import Jacaranda41Base

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- A single integer identity for n/d = min(1,a/b) · u/v. -/
abbrev jrcExtend (n d a b u v : ℕ) : Prop :=
  0 < d ∧ n * (b*v) = min a b * u * d

def jrcLink (x y : JbrRow) : Prop :=
  jrcExtend x.c x.cd (x.wd*x.a0*1000045^x.s) (x.w*x.ad0*1000000^x.s) y.c y.cd ∧
  jrcExtend x.z x.zd (x.wd*x.a0*1000040^x.t) (x.w*x.ad0*1000000^x.t) y.z y.zd ∧
  jrcExtend x.l0 x.ld0 x.a0 x.ad0 y.l0 y.ld0 ∧
  jrcExtend x.u0 x.ud0 (x.wd*x.a0) (x.w*x.ad0) y.u0 y.ud0

instance jrcLinkDec (x y : JbrRow) : Decidable (jrcLink x y) := by
  unfold jrcLink
  infer_instance

def jrcOne : JbrRow := ⟨1,1,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1⟩
def jrcTop (R : List JbrRow) : JbrRow := R.headD jrcOne
def jrcPairs (R : List JbrRow) := R.zip (R.tail ++ [jrcOne])

theorem jrc_links : ∀ z ∈ jrcPairs jrcRows, jrcLink z.1 z.2 := by decide +kernel

theorem jrc_pairs (x : JbrRow) (R : List JbrRow) :
    jrcPairs (x::R) = (x,jrcTop R) :: jrcPairs R := by
  cases R <;> rfl

theorem jrc_min {a b : ℕ} {x : ℚ} (hx : jbrRep a b x) :
    jbrRep (min a b) b (min 1 x) := by
  have bp : (0:ℚ) < b := by exact_mod_cast hx.1
  refine ⟨hx.1, ?_⟩
  by_cases le : a ≤ b
  · have small : x ≤ 1 := hx.2.ge.trans ((div_le_one bp).mpr (by exact_mod_cast le))
    rw [min_eq_left le, min_eq_right small, hx.2]
  have ge := le_of_not_ge le
  have big : 1 ≤ x := ((one_le_div bp).mpr (by exact_mod_cast ge : (b:ℚ) ≤ a)).trans hx.2.le
  rw [min_eq_right ge, div_self bp.ne', min_eq_left big]

theorem jrc_extend {n d a b u v : ℕ} {x y : ℚ} (step : jrcExtend n d a b u v)
    (hx : jbrRep a b x) (hy : jbrRep u v y) : jbrRep n d (min 1 x * y) := by
  have z := jbr_mul (jrc_min hx) hy
  have dp : (0:ℚ) < d := by exact_mod_cast step.1
  have bp : (0:ℚ) < (↑(b*v) : ℚ) := by exact_mod_cast z.1
  refine ⟨step.1, ?_⟩
  rw [←z.2, div_eq_div_iff dp.ne' bp.ne']
  exact_mod_cast step.2

theorem jrc_cons {n d a b u v k : ℕ} {f : ℕ → ℚ} {L : List ℕ} (nd : (k::L).Nodup)
    (step : jrcExtend n d a b u v) (hx : jbrRep a b (f k)) (hy : jbrRep u v (ixbFloor L f)) :
    jbrRep n d (ixbFloor (k::L) f) := by
  rw [ixb_floor_cons nd]
  exact jrc_extend step hx hy

#print axioms jrc_links
#print axioms jrc_pairs
#print axioms jrc_min
#print axioms jrc_extend
#print axioms jrc_cons

end FiveSeedForest
