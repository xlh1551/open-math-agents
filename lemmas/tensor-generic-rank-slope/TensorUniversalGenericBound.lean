import TensorEventualThreshold
import TensorGenericFamilies
namespace TensorEventualThreshold
open CriticalTensor TensorFixedSlice TensorGenericFamilies TensorAxisPermutation Arxiv.«0805.3777»

/-- A completely explicit uniform upper bound on the excess over dimension
count, for any fixed slice count. -/
def gapCap (n : ℕ) : ℕ :=
  max (n*(n+1)-baseline (n-3) n) ((n+1)*(n+2)-baseline (n-3) (n+1))

private theorem gap_at_start (n b : ℕ) (h : b=n ∨ b=n+1) :
    excess n b (threshold n b) ≤ gapCap n := by
  have upper := (threshold_iff n b _).mp (grid n b (b+1))
  rcases h with rfl|rfl
  · exact (Nat.sub_le_sub_right upper _).trans (le_max_left _ _)
  · exact (Nat.sub_le_sub_right upper _).trans (le_max_right _ _)

theorem threshold_within (n m : ℕ) (hn : 7≤n) (hm : n≤m) :
    threshold n m ≤ expected n m+gapCap n := by
  let b := n+(m-n)%2
  let t := (m-b)/2
  have shape : m=b+2*t := by dsimp [b,t]; omega
  have start : b=n ∨ b=n+1 := by dsimp [b]; omega
  have lo : n≤b := by omega
  let f (t : ℕ) := excess n (b+2*t) (threshold n (b+2*t))
  have dec : Antitone f := antitone_nat_of_succ_le fun t => by
    simpa only [f,Nat.mul_succ,Nat.add_assoc] using gap_step n (b+2*t) hn (by omega)
  have cap := (dec (Nat.zero_le t)).trans (show f 0 ≤ gapCap n by simpa [f] using gap_at_start n b start)
  change threshold n (b+2*t)-baseline (n-3) (b+2*t) ≤ gapCap n at cap
  rw [← shape] at cap
  have below := baseline_le (n-3) m (by omega)
  rw [show n-3+3=n by omega] at below
  omega

theorem generic_within (n m : ℕ) (hn : 7≤n) (hm : n≤m) {ds : List ℕ} (p : [n,m,m+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected n m ≤ g ∧ g ≤ expected n m+gapCap n := by
  obtain ⟨g,U,hu,du,hU⟩ := TensorGenericExistence.exists_generic n m (m+1)
  obtain ⟨V,_,dv,hV⟩ := TensorRankBand.consecutive_band
    (fun {_ _ _ _} sp => CriticalReduction.upper_of_witness sp)
    CriticalReduction.lower_of_count (by omega : 2≤n) (by omega : 1≤m)
    ((threshold_iff n m _).mpr (le_refl _))
  obtain ⟨T,ht,hT⟩ := dv.inter_open_nonempty U hu du.nonempty
  obtain ⟨lo,hi⟩ := hV T hT
  rw [hU T ht] at lo hi
  exact ⟨g,generic_of_perm p ⟨U,hu,du,hU⟩,lo,hi.trans (threshold_within n m hn hm)⟩
end TensorEventualThreshold
#print axioms TensorEventualThreshold.threshold_within
#print axioms TensorEventualThreshold.generic_within
