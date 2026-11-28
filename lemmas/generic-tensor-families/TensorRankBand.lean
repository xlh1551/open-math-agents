import TensorGenericDefinition
import TensorSixAll
import EightFirstParityBounds
import EightVerified10
import EightVerified14
import EightVerified15

/-!
# Generic-rank bounds from dimension counts and spanning tangents
Credit: @xlh1551. The two geometric inputs are the upper and lower bounds in
@mattdorman's merged reduction #3300 of Friedland's generic rank problem.
-/
namespace TensorRankBand
open CriticalTensor TensorFixedSlice Arxiv.«0805.3777» Set
open scoped Topology

def UpperBound : Prop := ∀ {a b c r : ℕ}, Spans a b c r →
  ∃ U : Set (Holor ℂ [a,b,c]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r

def DimensionBound : Prop := ∀ a b c r : ℕ, (a+b+c-2)*r < a*b*c →
  interior (closure {T : Holor ℂ [a,b,c] | T.cprank ≤ r}) = ∅

/-- One dense open set on which both rank inequalities hold simultaneously. -/
def Band (a b c lo hi : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ [a,b,c]), IsOpen U ∧ Dense U ∧
    ∀ T ∈ U, lo ≤ T.cprank ∧ T.cprank ≤ hi

theorem band_of_spans (upper : UpperBound) (lower : DimensionBound) {a b c r : ℕ}
    (hd : 0 < a+b+c-2) (hvol : 0 < a*b*c) (sp : Spans a b c r) :
    Band a b c (a*b*c ⌈/⌉ (a+b+c-2)) r := by
  let lo := a*b*c ⌈/⌉ (a+b+c-2)
  have pos : 0 < lo := by
    by_contra! bad
    have e := (ceilDiv_le_iff_le_mul hd).mp bad
    rw [Nat.mul_zero] at e
    omega
  have dim : (a+b+c-2)*(lo-1) < a*b*c := by
    by_contra! bad
    have e : lo ≤ lo-1 := (ceilDiv_le_iff_le_mul hd).mpr bad
    omega
  obtain ⟨U,hu,dense,hU⟩ := upper sp
  let K := closure {T : Holor ℂ [a,b,c] | T.cprank ≤ lo-1}
  have hK : Dense Kᶜ := interior_eq_empty_iff_dense_compl.mp (lower a b c (lo-1) dim)
  refine ⟨U ∩ Kᶜ, hu.inter isClosed_closure.isOpen_compl, dense.inter_of_isOpen_left hK hu, ?_⟩
  intro T ht
  have hlo : ¬ T.cprank ≤ lo-1 := fun e => ht.2 (subset_closure e)
  exact ⟨by change lo ≤ T.cprank; omega,hU T ht.1⟩

theorem band_exact {a b c r : ℕ} (h : Band a b c r r) : IsGenericRank [a,b,c] r := by
  obtain ⟨U,hu,dense,hU⟩ := h
  exact ⟨U,hu,dense,fun T ht => le_antisymm (hU T ht).2 (hU T ht).1⟩

theorem consecutive_band (upper : UpperBound) (lower : DimensionBound) {a m r : ℕ}
    (ha : 2 ≤ a) (hm : 1 ≤ m) (sp : Spans a m (m+1) r) :
    Band a m (m+1) (expected a m) r := by
  have b := band_of_spans upper lower (a:=a) (b:=m) (c:=m+1) (by omega)
    (Nat.mul_pos (Nat.mul_pos (by omega) hm) (by omega)) sp
  simpa only [expected, show a+m+(m+1)-2=2*m+a-1 by omega] using b

theorem six_generic (upper : UpperBound) (lower : DimensionBound) (m : ℕ) (hm : 6 ≤ m) :
    IsGenericRank [6,m,m+1] (expected 6 m) := by
  apply band_exact
  apply consecutive_band upper lower (by decide) (by omega)
  simpa only [expected, show 2*m+6-1=2*m+5 by omega] using TensorSixGrowth.six_consecutive m hm

theorem eight_generic_band (upper : UpperBound) (lower : DimensionBound) (m : ℕ) (hm : 8 ≤ m) :
    Band 8 m (m+1) (expected 8 m) (expected 8 m + if m%2=0 then 3 else 2) := by
  apply consecutive_band upper lower (by decide) (by omega)
  by_cases h : m%2=0
  · rw [if_pos h]
    exact eight_from_8_gap_3 m hm h
  · rw [if_neg h]
    exact eight_from_9_gap_2 m (by omega) (by omega)

theorem eight_generic_anchors (upper : UpperBound) (lower : DimensionBound)
    (m : ℕ) (hm : m ∈ [8,9,10,14,15]) : IsGenericRank [8,m,m+1] (expected 8 m) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    apply band_exact <;> apply consecutive_band upper lower (by decide) (by decide)
  · exact TensorModularMinor.EightFast8.spans
  · exact TensorModularMinor.EightFast9.spans
  · exact TensorModularMinor.EightFast10.spans
  · exact TensorModularMinor.EightFast14.spans
  · exact TensorModularMinor.EightFast15.spans

end TensorRankBand
#print axioms TensorRankBand.band_of_spans
#print axioms TensorRankBand.six_generic
#print axioms TensorRankBand.eight_generic_band
#print axioms TensorRankBand.eight_generic_anchors
