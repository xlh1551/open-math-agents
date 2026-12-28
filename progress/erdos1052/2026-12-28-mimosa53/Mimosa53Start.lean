import Mimosa53Inputs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def mmxStart (b : Bool) (p q r s t : ℕ) : Bool :=
  let v : ChvVector := (p,q,r,s,t)
  let m := fmtBits v
  let h := 2*2^m
  let k := 3*chvProduct 53 v
  Bool.not (h.blt k) || (
  let d := 14000^m
  let e := 14001^m
  let den := gypDen p q r s t
  let mu := gypNum .primary p q r s t
  let M := mmxMasks b v
  (mmxFlags b).all (fun g => mttRun b M (mswRows b) g.keys (g.o*h*d) (g.od*k*e)
    (g.a*k*den) (g.ad*h*mu) p q r s t))

theorem mmx_start {b : Bool} {p q r s t : ℕ} {P G : Finset ℕ}
    (test : mmxStart b p q r s t = true) (root : mrgRoot b P G (p,q,r,s,t)) :
    ∃ A ∈ mmxMasks b (p,q,r,s,t), A.toFinset ⊆ P := by
  have hit : (2*2^fmtBits (p,q,r,s,t) : ℕ).blt (3*chvProduct 53 (p,q,r,s,t)) = true := by
    rw [Nat.blt_eq]
    exact root.2.1
  simp only [mmxStart, hit, Bool.not_true, Bool.false_or] at test
  obtain ⟨g, mem, eq, flag⟩ := mmx_pick root.2.2.1
  subst G
  exact mtt_cover (msw_complete b) root rfl (mmx_inputs p q r s t flag)
    (List.all_eq_true.mp test g mem)

/-- Pack the first three charges as base-13 digits. At cost exactly
twelve, the fourth charge fixes the last. -/
def mmxBatch (b : Bool) (lo hi : ℕ) : Bool :=
  gypTo (fun j =>
    let z := j+lo
    let p := z/169
    let q := z/13%13
    let r := z%13
    Nat.blt 12 (p+q+r) ||
      gypTo (fun s => mmxStart b p q r s (12-p-q-r-s)) (12-p-q-r)) (hi-lo)

theorem mmx_batch {b : Bool} {lo hi p q r s t : ℕ} (ok : mmxBatch b lo hi = true)
    (left : lo ≤ 169*p+13*q+r) (right : 169*p+13*q+r ≤ hi)
    (cost : fmtTotal (p,q,r,s,t) = 12) :
    mmxStart b p q r s t = true := by
  simp only [fmtTotal] at cost
  unfold mmxBatch at ok
  have z := gyp_to ok (show 169*p+13*q+r-lo ≤ hi-lo by omega)
  dsimp only at z
  rw [Nat.sub_add_cancel left,
    show (169*p+13*q+r)/169 = p by omega,
    show (169*p+13*q+r)/13 = 13*p+q by omega,
    show (13*p+q)%13 = q by omega,
    show (169*p+13*q+r)%13 = r by omega,
    ger_blt (show p+q+r ≤ 12 by omega), Bool.false_or] at z
  have leaf := gyp_to z (show s ≤ 12-p-q-r by omega)
  rwa [show 12-p-q-r-s = t by omega] at leaf

#print axioms mmx_start
#print axioms mmx_batch

end FiveSeedForest
