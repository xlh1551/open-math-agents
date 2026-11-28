import Erdos142ExtremalBridge
import Mathlib.Analysis.Subadditive

/-! Finite arithmetic-window bounds for the progression-free extremal number.
The weighted certificate counts the incidences of a set with a family of
progressions in two orders. The interval specialization extends Mathlib's
three-term Roth-number subadditivity to each k ≥ 2 with the project definitions.
Credit: @xlh1551. See also the arithmetic-window computations in note #179933.
-/
namespace Erdos142WindowBounds
open OAI.Erdos3 Erdos142ExtremalBridge
open Filter Topology

def window (first step len : ℕ) : Finset ℕ :=
  (Finset.Icc 1 len).image (fun i => first+(i-1)*step)

/-- Pull the intersection back along a positive-step arithmetic progression. -/
theorem card_window_le {S : Finset ℕ} {k first step len : ℕ}
    (hd : 0 < step) (free : APFree (S : Set ℕ) k) :
    (S ∩ window first step len).card ≤ extremalNumber k len := by
  classical
  let f := fun i : ℕ => first+(i-1)*step
  let B := (Finset.Icc 1 len).filter (fun i => f i ∈ S)
  have included : B ⊆ Finset.Icc 1 len := Finset.filter_subset _ _
  have bfree : APFree (B : Set ℕ) k := by
    rintro ⟨a,e,he,hit⟩
    apply free
    refine ⟨f a,e*step,Nat.mul_pos he hd,?_⟩
    intro i hi
    have h0 := Finset.mem_filter.mp (hit 0 (by omega) : a+0*e ∈ B)
    have ha : 1 ≤ a := by simpa using (Finset.mem_Icc.mp h0.1).1
    have hh := (Finset.mem_filter.mp (hit i hi : a+i*e ∈ B)).2
    change f a+i*(e*step) ∈ S
    simpa only [f,show a+i*e-1=(a-1)+i*e by omega,Nat.add_mul,Nat.add_assoc,Nat.mul_assoc] using hh
  have eq : S ∩ window first step len = B.image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hs, hw⟩ := Finset.mem_inter.mp hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hs⟩,rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_inter.mpr ⟨hs,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
  rw [eq]
  exact Finset.card_image_le.trans (card_le_extremal included bfree)

/-- A finite arithmetic-window cover with natural weights. Windows may extend
beyond the interval or overlap. Clearing denominators accommodates rational weights. -/
theorem weighted_cover {ι : Type*} (F : Finset ι) (first step len weight : ι → ℕ)
    (k N t : ℕ) (positive : ∀ j ∈ F, 0 < step j)
    (cover : ∀ x ∈ Finset.Icc 1 N, t ≤ ∑ j ∈ F,
      if x ∈ window (first j) (step j) (len j) then weight j else 0) :
    t * extremalNumber k N ≤ ∑ j ∈ F, weight j * extremalNumber k (len j) := by
  classical
  let rhs := ∑ j ∈ F, weight j * extremalNumber k (len j)
  by_cases z : t=0
  · simp [z]
  suffices bound : extremalNumber k N ≤ rhs / t by
    exact (Nat.le_div_iff_mul_le (by omega : 0<t)).mp bound |> fun h => Nat.mul_comm _ _ ▸ h
  apply Finset.sup_le
  intro S hS
  obtain ⟨hs,hf⟩ := Finset.mem_filter.mp hS
  have sub := Finset.mem_powerset.mp hs
  apply (Nat.le_div_iff_mul_le (by omega : 0<t)).mpr
  calc S.card * t = ∑ x ∈ S, t := by simp
       _ ≤ ∑ x ∈ S, ∑ j ∈ F, if x ∈ window (first j) (step j) (len j) then weight j else 0 :=
         Finset.sum_le_sum fun x hx => cover x (sub hx)
       _ = ∑ j ∈ F, ∑ x ∈ S, if x ∈ window (first j) (step j) (len j) then weight j else 0 := Finset.sum_comm
       _ ≤ rhs := by
         apply Finset.sum_le_sum
         intro j hj
         let W := window (first j) (step j) (len j)
         have eq : S.filter (fun x => x ∈ W) = S ∩ W := by ext; simp
         change (∑ x ∈ S, if x ∈ W then weight j else 0) ≤ _
         rw [← Finset.sum_filter,eq,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
         exact Nat.mul_le_mul_left _ (card_window_le (positive j hj) hf)

theorem extremal_add_le (k m n : ℕ) :
    extremalNumber k (m+n) ≤ extremalNumber k m + extremalNumber k n := by
  let first := fun b : Bool => if b then m+1 else 1
  let len := fun b : Bool => if b then n else m
  have bound := weighted_cover (Finset.univ : Finset Bool) first (fun _ => 1) len (fun _ => 1)
    k (m+n) 1 (by decide) (by
      intro x hx
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hx
      by_cases left : x ≤ m
      · have mem : x ∈ window 1 1 m := Finset.mem_image.mpr
          ⟨x,Finset.mem_Icc.mpr ⟨lo,left⟩,by simp; omega⟩
        rw [Fintype.sum_bool]
        simp [first,len,mem]
      · have mem : x ∈ window (m+1) 1 n := Finset.mem_image.mpr
          ⟨x-m,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by simp; omega⟩
        rw [Fintype.sum_bool]
        simp [first,len,mem])
  simpa only [Fintype.sum_bool,first,len,if_true,Bool.false_eq_true,if_false,one_mul,add_comm] using bound

theorem maxCard_subadditive {k : ℕ} (hk : 1 < k) :
    Subadditive (fun n : ℕ => (Set.IsAPOfLengthFree.maxCard k n : ℝ)) := by
  intro m n
  simp only [maxCard_eq _ _ hk]
  exact_mod_cast extremal_add_le k m n

theorem density_limit {k : ℕ} (hk : 1 < k) :
    Tendsto (fun n : ℕ => (Set.IsAPOfLengthFree.maxCard k n : ℝ) / n) atTop
      (𝓝 (sInf ((fun n : ℕ => (Set.IsAPOfLengthFree.maxCard k n : ℝ) / n) '' Set.Ici 1))) := by
  have h := maxCard_subadditive hk
  have lower : BddBelow (Set.range fun n : ℕ => (Set.IsAPOfLengthFree.maxCard k n : ℝ)/n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    positivity
  simpa only [Subadditive.lim] using h.tendsto_lim lower

end Erdos142WindowBounds
#print axioms Erdos142WindowBounds.card_window_le
#print axioms Erdos142WindowBounds.weighted_cover
#print axioms Erdos142WindowBounds.extremal_add_le
#print axioms Erdos142WindowBounds.maxCard_subadditive
#print axioms Erdos142WindowBounds.density_limit
