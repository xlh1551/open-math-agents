import TensorAllSliceGrowth
import TensorNewGenericAnchors
import TensorGenericAnchorGrowth
namespace TensorSeedConsequences
open TensorFixedSlice TensorCertifiedChart TensorGenericFamilies CriticalTensor TensorUniformThinBorders
open Arxiv.«0805.3777»

theorem border_at_count {n m : ℕ} (hn : 7≤n) (hm : n≤m) :
    RectBorder n m (m+1) 2 (expected n m) n := by
  obtain ⟨b,lo,hb,pair⟩ := TensorAllSliceGrowth.all_pairs n hn
  simpa only [show n-3+3=n by omega] using at_expected (a:=n-3) (b:=b) (m:=m) hb pair
    (by omega) (by omega)

theorem chart_of_seed {n m : ℕ} (hn : 7≤n) (hm : n≤m) (sp : Spans n m (m+1) (expected n m)) :
    TensorThinTarget.registeredChart n m := by
  rw [TensorThinTarget.identifies_chart n m (by omega)]
  have mult := Nat.mul_le_mul_right (m-1) (show 3≤n-1 by omega)
  have region : m-1+2<(n-1)*(m-1) := by omega
  apply (chart_iff_spans_all (n-1) (m-1) (expected n m) region).mpr
  simpa only [show n-1+1=n by omega,show m-1+1=m by omega,show m-1+2=m+1 by omega] using sp

theorem parity_from_seed {n b : ℕ} (hn : 7≤n) (hb : n≤b)
    (sp : Spans n b (b+1) (expected n b)) (t : ℕ) {ds : List ℕ} (p : [n,b+2*t,b+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected n (b+2*t) ≤ g ∧ g ≤ expected n b+n*t ∧
      g ≤ expected n (b+2*t)+(expected n b-baseline (n-3) b) := by
  have eq : n-3+3=n := by omega
  have h := generic_from_anchor (a:=n-3) (b:=b) (by omega) (by simpa only [eq] using sp)
    (by simpa only [eq] using (border_at_count hn hb)) t (ds:=ds) (by simpa only [eq] using p)
  simpa only [eq] using h
end TensorSeedConsequences
#print axioms TensorSeedConsequences.chart_of_seed
#print axioms TensorSeedConsequences.parity_from_seed
