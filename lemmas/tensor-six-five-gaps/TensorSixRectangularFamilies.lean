import TensorNearbyFormats
import TensorRectGrowth

/-! Finite seed-and-border reductions for exact square and gap-two six-slice
generic ranks. The width-two crossing argument is @mattdorman's. -/
namespace TensorSixRectangularFamilies
open CriticalTensor TensorNearbyFormats TensorRankBand Arxiv.«0805.3777» TensorAxisPermutation

def Anchor (b c r : ℕ) := Spans 6 b c r ∧ RectBorder 6 b c 2 r 6

private theorem grow {b c r : ℕ} (h : Anchor b c r) (t : ℕ) :
    Spans 6 (b+2*t) (c+2*t) (r+6*t) :=
  grow_rect 6 b c 2 r 6 t h.1 h.2 (cross_width_two 6 (by decide))

private theorem generic {b c r : ℕ} (hb : 0<b) (hc : 0<c)
    (hit : Spans 6 b c r) (eq : count 6 b c=r) {ds : List ℕ} (p : [6,b,c].Perm ds) :
    IsGenericRank ds r := by
  obtain ⟨g,hg⟩ := TensorGenericExistence.exists_generic 6 b c
  have lo := count_le_generic (by omega) hg
  rw [eq] at lo
  obtain ⟨U,hu,du,rank⟩ := hg
  obtain ⟨V,_,dv,up⟩ := CriticalReduction.upper_of_witness hit
  obtain ⟨T,ht,hT⟩ := dv.inter_open_nonempty U hu du.nonempty
  have hi : g≤r := by simpa only [rank T ht] using up T hT
  rw [← le_antisymm hi lo]
  exact generic_of_perm p ⟨U,hu,du,rank⟩

private theorem ceil_succ {v d q : ℕ} (hd : 0<d) (lo : d*q<v) (hi : v≤d*(q+1)) :
    v ⌈/⌉ d = q+1 := by
  apply le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hi)
  have h : ¬ v ⌈/⌉ d ≤ q := fun h => (Nat.not_le_of_lt lo) ((ceilDiv_le_iff_le_mul hd).mp h)
  omega

theorem count_gap_two {m : ℕ} (hm : 6≤m) : count 6 m (m+2) = 3*m-2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold count
  rw [show 6+(6+j)+(6+j+2)-2=18+2*j by omega,show 3*(6+j)-2=(15+3*j)+1 by omega]
  apply ceil_succ (by omega) <;> ring_nf <;> omega

theorem count_square {m : ℕ} (hm : 6≤m) : count 6 m m = if m<10 then 3*m-4 else 3*m-5 := by
  split
  · interval_cases m <;> decide
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 10≤m by omega)
    unfold count
    rw [show 6+(10+j)+(10+j)-2=24+2*j by omega,show 3*(10+j)-5=(24+3*j)+1 by omega]
    apply ceil_succ (by omega) <;> ring_nf <;> omega

theorem gap_two_of_anchors (A : Anchor 6 8 16) (B : Anchor 7 9 19) {m : ℕ} (hm : 6≤m)
    {ds : List ℕ} (p : [6,m,m+2].Perm ds) : IsGenericRank ds (3*m-2) := by
  apply generic (by omega) (by omega) _ (count_gap_two hm) p
  by_cases par : m%2=0
  · obtain ⟨t,rt⟩ : ∃ t, m=6+2*t := ⟨(m-6)/2,by omega⟩
    simpa only [← rt,show 8+2*t=m+2 by omega,show 16+6*t=3*m-2 by omega] using grow A t
  · obtain ⟨t,rt⟩ : ∃ t, m=7+2*t := ⟨(m-7)/2,by omega⟩
    simpa only [← rt,show 9+2*t=m+2 by omega,show 19+6*t=3*m-2 by omega] using grow B t

theorem square_of_anchors (A : Anchor 6 6 14) (B : Anchor 7 7 17)
    (C : Anchor 10 10 25) (D : Anchor 11 11 28) {m : ℕ} (hm : 6≤m)
    {ds : List ℕ} (p : [6,m,m].Perm ds) : IsGenericRank ds (if m<10 then 3*m-4 else 3*m-5) := by
  apply generic (by omega) (by omega) _ (count_square hm) p
  split
  · interval_cases m
    · exact A.1
    · exact B.1
    · exact grow A 1
    · exact grow B 1
  · by_cases par : m%2=0
    · obtain ⟨t,rt⟩ : ∃ t, m=10+2*t := ⟨(m-10)/2,by omega⟩
      simpa only [← rt,show 25+6*t=3*m-5 by omega] using grow C t
    · obtain ⟨t,rt⟩ : ∃ t, m=11+2*t := ⟨(m-11)/2,by omega⟩
      simpa only [← rt,show 28+6*t=3*m-5 by omega] using grow D t

end TensorSixRectangularFamilies
#print axioms TensorSixRectangularFamilies.count_gap_two
#print axioms TensorSixRectangularFamilies.count_square
#print axioms TensorSixRectangularFamilies.gap_two_of_anchors
#print axioms TensorSixRectangularFamilies.square_of_anchors
