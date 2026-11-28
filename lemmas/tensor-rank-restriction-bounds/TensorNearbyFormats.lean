import TensorDimensionRestriction
import TensorGenericFamilies

/-! Bounds for four infinite tensor families near the solved consecutive formats.
Shrink one of the two long axes by one in the nearest larger consecutive format.
The resulting upper rank is within two of the rectangular parameter count.
-/
namespace TensorNearbyFormats
open Arxiv.«0805.3777» TensorFixedSlice TensorAxisPermutation TensorDimensionRestriction

def count (a b c : ℕ) := a*b*c ⌈/⌉ (a+b+c-2)

theorem count_le_generic {a b c g : ℕ} (hp : 0 < a+b+c-2) (rank : IsGenericRank [a,b,c] g) :
    count a b c ≤ g := by
  apply (ceilDiv_le_iff_le_mul hp).mpr
  by_contra! small
  obtain ⟨U,_,dense,hU⟩ := rank
  have d : Dense {T : Holor ℂ [a,b,c] | T.cprank ≤ g} :=
    dense.mono (fun T hT => (hU T hT).le)
  have empty := CriticalReduction.lower_of_count a b c g small
  rw [d.closure_eq,interior_univ] at empty
  exact Set.univ_nonempty.ne_empty empty

private theorem ceil_shift {x y p q : ℕ} (hp : 0<p) (hq : 0<q)
    (cross : p*x ≤ q*(y+2*p)) : x ⌈/⌉ q ≤ y ⌈/⌉ p + 2 := by
  have hy : y ≤ p*(y ⌈/⌉ p) := (ceilDiv_le_iff_le_mul hp).mp (le_refl _)
  apply (ceilDiv_le_iff_le_mul hq).mpr
  apply Nat.le_of_mul_le_mul_left _ hp
  calc p*x ≤ q*(y+2*p) := cross
       _ ≤ q*(p*(y ⌈/⌉ p)+2*p) := by gcongr
       _ = p*(q*((y ⌈/⌉ p)+2)) := by ring

private theorem square_gap {a m : ℕ} (a67 : a=6 ∨ a=7) (hm : a≤m) :
    expected a m ≤ count a m m + 2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases a67 with rfl | rfl <;> unfold count expected <;>
    apply ceil_shift (by omega) (by omega)
  · rw [show 6+(6+j)+(6+j)-2=16+2*j by omega,show 2*(6+j)+6-1=17+2*j by omega]
    ring_nf; omega
  · rw [show 7+(7+j)+(7+j)-2=19+2*j by omega,show 2*(7+j)+7-1=20+2*j by omega]
    ring_nf; omega

private theorem gap_two {a m : ℕ} (a67 : a=6 ∨ a=7) (hm : a≤m) :
    expected a (m+1) ≤ count a m (m+2) + 2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases a67 with rfl | rfl <;> unfold count expected <;>
    apply ceil_shift (by omega) (by omega)
  · rw [show 6+(6+j)+(6+j+2)-2=18+2*j by omega,show 2*(6+j+1)+6-1=19+2*j by omega]
    ring_nf; omega
  · rw [show 7+(7+j)+(7+j+2)-2=21+2*j by omega,show 2*(7+j+1)+7-1=22+2*j by omega]
    ring_nf; omega

private theorem large_rank {a m : ℕ} (a67 : a=6 ∨ a=7) (hm : a≤m) :
    IsGenericRank [a,m,m+1] (expected a m) := by
  rcases a67 with rfl | rfl
  · exact TensorGenericFamilies.six hm (.refl _)
  · exact TensorGenericFamilies.seven hm (.refl _)

/-- In each 6- and 7-slice square family the dimension count is accurate to two. -/
theorem square_generic {a m : ℕ} (a67 : a=6 ∨ a=7) (hm : a≤m) {ds : List ℕ}
    (p : [a,m,m].Perm ds) : ∃ g, IsGenericRank ds g ∧ count a m m ≤ g ∧
      g ≤ expected a m ∧ g ≤ count a m m + 2 := by
  obtain ⟨g,hg⟩ := TensorGenericExistence.exists_generic a m m
  have h := generic_mono (.cons (le_refl a) (.cons (le_refl m) (.cons (Nat.le_succ m) .nil))) hg (large_rank a67 hm)
  exact ⟨g,generic_of_perm p hg,count_le_generic (by omega) hg,h,h.trans (square_gap a67 hm)⟩

/-- When the two long axes differ by two, the same additive error suffices. -/
theorem difference_two_generic {a m : ℕ} (a67 : a=6 ∨ a=7) (hm : a≤m) {ds : List ℕ}
    (p : [a,m,m+2].Perm ds) : ∃ g, IsGenericRank ds g ∧ count a m (m+2) ≤ g ∧
      g ≤ expected a (m+1) ∧ g ≤ count a m (m+2) + 2 := by
  obtain ⟨g,hg⟩ := TensorGenericExistence.exists_generic a m (m+2)
  have h := generic_mono (.cons (le_refl a) (.cons (Nat.le_succ m) (.cons (le_refl (m+2)) .nil)))
    hg (large_rank (m:=m+1) a67 (by omega))
  exact ⟨g,generic_of_perm p hg,count_le_generic (by omega) hg,h,h.trans (gap_two a67 hm)⟩

private theorem exact_ceiling {v d q : ℕ} (hd : 0<d) (lo : d*q < v)
    (hi : v ≤ d*(q+1)) : v ⌈/⌉ d = q+1 := by
  apply le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hi)
  have h : ¬ v ⌈/⌉ d ≤ q := fun h => (Nat.not_le_of_lt lo) ((ceilDiv_le_iff_le_mul hd).mp h)
  omega

private theorem six_tail (j : ℕ) : expected 6 (20+j) = (55+3*j)+1 := by
  unfold expected
  rw [show 2*(20+j)+6-1=45+2*j by omega]
  apply exact_ceiling (by omega) <;> ring_nf <;> omega

/-- For six square slices from m=20 onward, only two ranks remain possible. -/
theorem six_square_pair {m : ℕ} (hm : 20≤m) {ds : List ℕ} (p : [6,m,m].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ (g=3*m-5 ∨ g=3*m-4) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨g,hg,lo,hi,_⟩ := square_generic (Or.inl rfl) (by omega) p
  have countEq : count 6 (20+j) (20+j) = (54+3*j)+1 := by
    unfold count
    rw [show 6+(20+j)+(20+j)-2=44+2*j by omega]
    apply exact_ceiling (by omega) <;> ring_nf <;> omega
  rw [countEq] at lo
  rw [six_tail] at hi
  exact ⟨g,hg,by omega⟩

/-- When the gap is two, the two-rank alternative starts at m=19. -/
theorem six_gap_pair {m : ℕ} (hm : 19≤m) {ds : List ℕ} (p : [6,m,m+2].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ (g=3*m-2 ∨ g=3*m-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨g,hg,lo,hi,_⟩ := difference_two_generic (Or.inl rfl) (by omega) p
  have countEq : count 6 (19+j) (19+j+2) = (54+3*j)+1 := by
    unfold count
    rw [show 6+(19+j)+(19+j+2)-2=44+2*j by omega]
    apply exact_ceiling (by omega) <;> ring_nf <;> omega
  rw [countEq] at lo
  rw [show 19+j+1=20+j by omega,six_tail] at hi
  exact ⟨g,hg,by omega⟩

end TensorNearbyFormats
#print axioms TensorNearbyFormats.count_le_generic
#print axioms TensorNearbyFormats.square_generic
#print axioms TensorNearbyFormats.difference_two_generic

#print axioms TensorNearbyFormats.six_square_pair
#print axioms TensorNearbyFormats.six_gap_pair
