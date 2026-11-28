import TensorBorderIteration
import TensorGenericAnchorGrowth
import TensorNinePartialBounds

/-! Two small border certificates per slice count suffice for every regular
propagation and every arithmetic anchor. Only the full tangent seeds remain
format-specific. -/
namespace TensorUniformThinBorders
open CriticalTensor TensorFixedSlice TensorBorderPropagation Arxiv.«0805.3777»

def Thin (a b : ℕ) := RectBorder (a+3) b (b+1) 2 (baseline a b) (a+3)
def Pair (a b : ℕ) := Thin a b ∧ Thin a (b+1)

private theorem linear_growth {a b : ℕ} (hb : a≤2*b) (t : ℕ) :
    baseline a (b+2*t)=baseline a b+(a+3)*t := by
  unfold baseline
  rw [show 2*(b+2*t)-a=2*b-a+4*t by omega,Nat.mul_add,
    show (a+3)*(4*t)=4*((a+3)*t) by ring]
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem thin_next {a b : ℕ} (hb : a≤2*b) (h : Thin a b) (t : ℕ) : Thin a (b+2*t) := by
  have next := border_steps h (cross_width_two (a+3) (by omega)) t
  unfold Thin
  rw [linear_growth hb,show b+2*t+1=b+1+2*t by omega]
  exact next

theorem all_borders {a b : ℕ} (hb : a≤2*b) (pair : Pair a b) {m : ℕ} (hm : b≤m) : Thin a m := by
  by_cases par : m%2=b%2
  · obtain ⟨t,rfl⟩ : ∃ t, m=b+2*t := ⟨(m-b)/2,by omega⟩
    exact thin_next hb pair.1 t
  · obtain ⟨t,rfl⟩ : ∃ t, m=b+1+2*t := ⟨(m-b-1)/2,by omega⟩
    exact thin_next (by omega) pair.2 t

theorem at_expected {a b m : ℕ} (hb : a≤2*b) (pair : Pair a b) (hm : b≤m) (ha : a≤m) :
    RectBorder (a+3) m (m+1) 2 (expected (a+3) m) (a+3) :=
  border_mono (baseline_le a m ha) (all_borders hb pair hm)

theorem all_from_seed_anchors {a b : ℕ} (low : b≤a+3) (hb : a≤2*b) (pair : Pair a b)
    (seeds : ∀ m, TensorFixedSlice.Anchor a m → Spans (a+3) m (m+1) (expected (a+3) m))
    (m : ℕ) (hm : a+3≤m) : Spans (a+3) m (m+1) (expected (a+3) m) := by
  apply of_earlier_anchors a m hm
  intro j hj _ _
  have hj' : a+3≤j := by rcases hj with e|e|⟨p,hp,e,_⟩ <;> omega
  exact ⟨seeds j hj,at_expected hb pair (by omega) (by omega)⟩

/-- The thin threshold is sufficient even at a point count below the
dimension count, when a spanning assumption is supplied separately. -/
theorem propagate {a b m r : ℕ} (hb : a≤2*b) (pair : Pair a b) (hm : b≤m)
    (hr : baseline a m≤r) (sp : Spans (a+3) m (m+1) r) :
    Spans (a+3) (m+2) (m+2+1) (r+(a+3)) := by
  simpa only [Nat.mul_one,show m+1+2=m+2+1 by omega] using
    grow_rect (a+3) m (m+1) 2 r (a+3) 1 sp (border_mono hr (all_borders hb pair hm))
      (cross_width_two (a+3) (by omega))

end TensorUniformThinBorders
#print axioms TensorUniformThinBorders.all_borders
#print axioms TensorUniformThinBorders.at_expected
#print axioms TensorUniformThinBorders.all_from_seed_anchors
#print axioms TensorUniformThinBorders.propagate
