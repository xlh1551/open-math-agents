import TensorAllSliceGrowth
import TensorRankBand

/-! The minimum point count in the anchored tangent test eventually grows
affinely on each parity class, for every fixed first dimension at least seven. -/
namespace TensorEventualThreshold
open CriticalTensor TensorFixedSlice TensorUniformThinBorders TensorAllSliceGrowth

/-- Vary the first factor at every coordinate pair on the other axes. -/
theorem grid (n b c : ℕ) : Spans n b c (b*c) := by
  classical
  let e : Fin (b*c) ≃ Fin b × Fin c := finProdFinEquiv.symm
  refine ⟨fun _ _ => 0,fun t j => if (e t).1=j then 1 else 0,
    fun t k => if (e t).2=k then 1 else 0,?_⟩
  intro H
  refine ⟨fun t i => H i (e t).1 (e t).2,fun _ _ => 0,fun _ _ => 0,?_⟩
  intro i j k
  simp only [zero_mul,add_zero]
  rw [e.sum_comp (fun q => H i q.1 q.2*((if q.1=j then 1 else 0)*(if q.2=k then 1 else 0)))]
  simp [Fintype.sum_prod_type,mul_ite]

noncomputable def threshold (n m : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ r, Spans n m (m+1) r from ⟨_,grid n m (m+1)⟩)

theorem threshold_iff (n m r : ℕ) : Spans n m (m+1) r ↔ threshold n m ≤ r := by
  classical
  constructor
  · exact Nat.find_min' _
  · intro le
    exact TensorSixGrowth.spans_mono le (Nat.find_spec _)

theorem count_lower (n m : ℕ) (hn : 7≤n) (hm : n≤m) : expected n m ≤ threshold n m := by
  have hn' : n-1+1=n := by omega
  have hm' : m-1+1=m := by omega
  have w := (threshold_iff n m _).mpr (le_refl _)
  have h := TensorSixGrowth.necessary (a:=n-1) (b:=m-1) (c:=m+1)
    (by simpa only [hn',hm'] using w : Spans (n-1+1) (m-1+1) (m+1) (threshold n m))
  apply (ceilDiv_le_iff_le_mul (by omega : 0<2*m+n-1)).mpr
  simpa only [hn',hm',show n-1+(m-1)+(m+1)=2*m+n-1 by omega,Nat.mul_comm (threshold n m)] using h

theorem threshold_step (n m : ℕ) (hn : 7≤n) (hm : n≤m) :
    threshold n (m+2) ≤ threshold n m+n := by
  obtain ⟨b,lo,hb,pair⟩ := all_pairs n hn
  have eq : n-3+3=n := by omega
  have low := baseline_le (n-3) m (by omega)
  rw [eq] at low
  have old := (threshold_iff n m _).mpr (le_refl _)
  have next := propagate (a:=n-3) (m:=m) hb pair (by omega) (low.trans (count_lower n m hn hm))
    (by simpa only [eq] using old)
  exact (threshold_iff n (m+2) _).mp (by simpa only [eq] using next)

def excess (n m r : ℕ) := r - baseline (n-3) m

private theorem base_lower (n m : ℕ) (hn : 7≤n) (hm : n≤m) : baseline (n-3) m ≤ threshold n m := by
  have h := baseline_le (n-3) m (by omega)
  rw [show n-3+3=n by omega] at h
  exact h.trans (count_lower n m hn hm)

theorem gap_step (n m : ℕ) (hn : 7≤n) (hm : n≤m) :
    excess n (m+2) (threshold n (m+2)) ≤ excess n m (threshold n m) := by
  have h := threshold_step n m hn hm
  have old := base_lower n m hn hm
  unfold excess
  have b := baseline_growth (n-3) m 1 (by omega)
  rw [Nat.mul_one,Nat.mul_one,show n-3+3=n by omega] at b
  rw [b]
  omega

/-- On each parity tail the integer excess over the affine baseline is
nonincreasing. Its smallest attained value is permanent. -/
theorem eventual_affine (n m : ℕ) (hn : 7≤n) (hm : n≤m) :
    ∃ t₀, ∀ t, t₀≤t → threshold n (m+2*t) = threshold n (m+2*t₀) + n*(t-t₀) := by
  classical
  let f (t : ℕ) := excess n (m+2*t) (threshold n (m+2*t))
  have dec : Antitone f := antitone_nat_of_succ_le fun t => by
    simpa only [f,Nat.mul_succ,Nat.add_assoc] using gap_step n (m+2*t) hn (by omega)
  have exists_min : ∃ v, ∃ t, f t=v := ⟨f 0,0,rfl⟩
  obtain ⟨t₀,ht⟩ := Nat.find_spec exists_min
  refine ⟨t₀,fun t h => ?_⟩
  have eq : f t=f t₀ := le_antisymm (dec h) (by rw [ht]; exact Nat.find_min' exists_min ⟨t,rfl⟩)
  have lo := base_lower n (m+2*t) hn (by omega)
  have lo' := base_lower n (m+2*t₀) hn (by omega)
  change threshold n (m+2*t) - baseline (n-3) (m+2*t) =
    threshold n (m+2*t₀) - baseline (n-3) (m+2*t₀) at eq
  have step := baseline_growth (n-3) (m+2*t₀) (t-t₀) (by omega)
  rw [show m+2*t₀+2*(t-t₀)=m+2*t by omega,show n-3+3=n by omega] at step
  omega

end TensorEventualThreshold
#print axioms TensorEventualThreshold.grid
#print axioms TensorEventualThreshold.threshold_step
#print axioms TensorEventualThreshold.eventual_affine
