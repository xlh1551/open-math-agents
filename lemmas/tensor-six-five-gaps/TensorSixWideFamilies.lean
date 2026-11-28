import TensorSixRectangularFamilies

namespace TensorSixRectangularFamilies
open CriticalTensor TensorNearbyFormats Arxiv.«0805.3777»

private theorem generic_exact {b c r : ℕ} (hit : Spans 6 b c r) (dim : 0 < b) (dim' : 0 < c)
    (eq : count 6 b c=r) {ds : List ℕ} (p : [6,b,c].Perm ds) : IsGenericRank ds r := by
  apply TensorAxisPermutation.generic_of_perm p
  apply TensorRankBand.band_exact
  rw [← eq] at hit ⊢
  exact TensorRankBand.band_of_spans (fun {_ _ _ _} x => CriticalReduction.upper_of_witness x)
    CriticalReduction.lower_of_count (by omega) (by positivity) hit

private theorem from_anchor {b c r : ℕ} (h : Anchor b c r) (t : ℕ) :
    Spans 6 (b+2*t) (c+2*t) (r+6*t) :=
  grow_rect 6 b c 2 r 6 t h.1 h.2 (cross_width_two 6 (by decide))

theorem count_gap_four (m : ℕ) : count 6 m (m+4)=3*m := by
  unfold count
  rw [show 6+m+(m+4)-2=2*(m+4) by omega,show 6*m*(m+4)=2*(m+4)*(3*m) by ring]
  have hd : 0<2*(m+4) := by omega
  apply le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr (le_refl _))
  exact Nat.le_of_mul_le_mul_left ((ceilDiv_le_iff_le_mul hd).mp (le_refl _)) hd

theorem count_gap_three {m : ℕ} (hm : 6≤m) : count 6 m (m+3) = if m=6 then 18 else 3*m-1 := by
  split
  · subst m; decide
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 7≤m by omega)
    unfold count
    rw [show 6+(7+j)+(7+j+3)-2=21+2*j by omega,show 3*(7+j)-1=(19+3*j)+1 by omega]
    have hd : 0<21+2*j := by omega
    apply le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr (by ring_nf; omega))
    have low : (21+2*j)*(19+3*j)<6*(7+j)*(7+j+3) := by ring_nf; omega
    have h : ¬ 6*(7+j)*(7+j+3) ⌈/⌉ (21+2*j) ≤ 19+3*j :=
      fun e => (Nat.not_le_of_lt low) ((ceilDiv_le_iff_le_mul hd).mp e)
    omega

theorem gap_four_of_anchors (A : Anchor 6 10 18) (B : Anchor 7 11 21) {m : ℕ} (hm : 6≤m)
    {ds : List ℕ} (p : [6,m,m+4].Perm ds) : IsGenericRank ds (3*m) := by
  apply generic_exact _ (by omega) (by omega) (count_gap_four m) p
  by_cases par : m%2=0
  · obtain ⟨t,rt⟩ : ∃ t, m=6+2*t := ⟨(m-6)/2,by omega⟩
    simpa only [← rt,show 10+2*t=m+4 by omega,show 18+6*t=3*m by omega] using from_anchor A t
  · obtain ⟨t,rt⟩ : ∃ t, m=7+2*t := ⟨(m-7)/2,by omega⟩
    simpa only [← rt,show 11+2*t=m+4 by omega,show 21+6*t=3*m by omega] using from_anchor B t

theorem gap_three_of_anchors (S : Spans 6 6 9 18) (A : Anchor 7 10 20) (B : Anchor 8 11 23)
    {m : ℕ} (hm : 6≤m) {ds : List ℕ} (p : [6,m,m+3].Perm ds) :
    IsGenericRank ds (if m=6 then 18 else 3*m-1) := by
  apply generic_exact _ (by omega) (by omega) (count_gap_three hm) p
  split
  · subst m; exact S
  · by_cases par : m%2=0
    · obtain ⟨t,rt⟩ : ∃ t, m=8+2*t := ⟨(m-8)/2,by omega⟩
      simpa only [← rt,show 11+2*t=m+3 by omega,show 23+6*t=3*m-1 by omega] using from_anchor B t
    · obtain ⟨t,rt⟩ : ∃ t, m=7+2*t := ⟨(m-7)/2,by omega⟩
      simpa only [← rt,show 10+2*t=m+3 by omega,show 20+6*t=3*m-1 by omega] using from_anchor A t

end TensorSixRectangularFamilies
#print axioms TensorSixRectangularFamilies.count_gap_four
#print axioms TensorSixRectangularFamilies.count_gap_three
#print axioms TensorSixRectangularFamilies.gap_four_of_anchors
#print axioms TensorSixRectangularFamilies.gap_three_of_anchors
