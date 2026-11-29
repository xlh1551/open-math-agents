import OrdinarySmoothSupport
import OrdinaryReciprocalTail
namespace OrdinaryDyadicSupport
open Finset

def smoothBound (d j : ℕ) : ℚ := 8*((j:ℚ)+4)^d / 2^j

/-- Once n ≥ 3d, incrementing n increases its d-th power by at most half. -/
theorem polynomial_ratio (n d : ℕ) (size : 3*d≤n) : 2*(n+1)^d ≤ 3*n^d := by
  have aux (i : ℕ) : ((n:ℚ)-i)*((n:ℚ)+1)^i ≤ (n:ℚ)*n^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : ((n:ℚ)-(i+1))*((n:ℚ)+1) ≤ (n:ℚ)*((n:ℚ)-i) := by nlinarith
      have mult := mul_le_mul_of_nonneg_right e (show 0≤((n:ℚ)+1)^i by positivity)
      have prev := mul_le_mul_of_nonneg_left ih (show 0≤(n:ℚ) by positivity)
      push_cast
      rw [pow_succ,pow_succ]
      nlinarith only [mult,prev]
  by_cases z : n=0
  · subst n
    have : d=0 := by omega
    simp [this]
  have sz : 3*(d:ℚ)≤n := by exact_mod_cast size
  have np : 0<(n:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero z
  have e := mul_le_mul_of_nonneg_right (show 2*(n:ℚ)≤3*(n-d) by linarith) (show 0≤((n:ℚ)+1)^d by positivity)
  have r : (n:ℚ)*(2*((n:ℚ)+1)^d) ≤ n*(3*(n:ℚ)^d) := by nlinarith only [e,aux d]
  exact_mod_cast (mul_le_mul_iff_right₀ np).mp r

private theorem smooth_step (d j : ℕ) (sz : 3*d≤j) :
    2*((j:ℚ)+4)^d/2^j+smoothBound d (j+1)≤smoothBound d j := by
  have step : 2*(((j:ℚ)+4)+1)^d ≤ 3*((j:ℚ)+4)^d := by exact_mod_cast polynomial_ratio (j+4) d (by omega)
  unfold smoothBound
  push_cast
  rw [pow_succ (2:ℚ) j,show (j:ℚ)+1+4=(j+4)+1 by ring]
  field_simp
  nlinarith only [step]

theorem tail_from_count {P : Finset ℕ} {d j : ℕ} (big : 3*d≤j)
    (count : ∀i : ℕ,(below P (i+1)).card≤2*(i+4)^d) : tail P j≤smoothBound d j := by
  classical
  have aux (t : ℕ) : ∀ j : ℕ, 3*d≤j → (∀p∈P,p≤2^(j+t)+1) → tail P j≤smoothBound d j := by
    induction t with
    | zero =>
      intro j jd aboveAll
      have emp : above P j=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p pm => by
        obtain ⟨mem,lt⟩ := Finset.mem_filter.mp pm
        have z := aboveAll p mem
        simp only [Nat.add_zero] at z
        omega
      simp only [tail,emp,Finset.sum_empty]
      unfold smoothBound
      positivity
    | succ t ih =>
      intro j jd limit
      let D := (above P j).filter (fun p => p≤2^(j+1)+1)
      have rest := ih (j+1) (by omega) (by rw [show j+1+t=j+(t+1) by omega];exact limit)
      have dsub : D⊆below P (j+1) := fun p dp => by
        obtain ⟨pp,le⟩ := mem_filter.mp dp
        exact mem_filter.mpr ⟨(mem_filter.mp pp).1,le⟩
      have ct := (card_le_card dsub).trans (count j)
      have piece : ∑p∈D,(1/(p:ℚ)) ≤ 2*((j:ℚ)+4)^d/2^j := by
        calc ∑p∈D,(1/(p:ℚ)) ≤ ∑_p∈D,(1/(2:ℚ)^j) := by
               apply sum_le_sum
               intro p dp
               have lower := (mem_filter.mp (mem_filter.mp dp).1).2
               exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2^j≤p by omega))
             _ = (D.card:ℚ)/2^j := by simp [div_eq_mul_inv]
             _ ≤ _ := by
               apply div_le_div_of_nonneg_right _ (by positivity)
               exact_mod_cast ct
      have part : D ∪ above P (j+1)=above P j := by
        ext p
        constructor
        · intro inD
          rcases mem_union.mp inD with left|right
          · exact (mem_filter.mp left).1
          · obtain ⟨pm,gt⟩ := mem_filter.mp right
            rw [pow_succ] at gt
            exact mem_filter.mpr ⟨pm,by omega⟩
        · intro pm
          by_cases small : p≤2^(j+1)+1
          · exact mem_union_left _ (mem_filter.mpr ⟨pm,small⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp pm).1,by omega⟩)
      have dis : Disjoint D (above P (j+1)) := Finset.disjoint_left.mpr fun p dp pp =>
        (Nat.not_lt_of_ge (mem_filter.mp dp).2) (mem_filter.mp pp).2
      change ∑p∈above P j,1/(p:ℚ) ≤ _
      rw [←part,sum_union dis]
      exact (add_le_add piece rest).trans (smooth_step d j jd)
  let t := P.sup id
  apply aux t j big
  intro p pm
  have le : p≤t := le_sup (f:=id) pm
  have grow := Nat.lt_two_pow_self (n:=j+t)
  omega

theorem smooth_reciprocal_tail {P B : Finset ℕ} (H : SmoothData P B) (nonempty : B.Nonempty)
    {j : ℕ} (big : 3*(B.card+1)≤j) : tail P j≤smoothBound (B.card+1) j := by
  apply tail_from_count big
  intro i
  have ct := smooth_count H (i+1)
  have bp : 1≤B.card := card_pos.mpr nonempty
  have lp : i+4≤(i+4)^B.card := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < i+4 by omega) bp
  have size : (i+1+3)^B.card+(i+1)+2≤2*(i+4)^B.card := by
    rw [show i+1+3=i+4 by omega]
    omega
  refine ct.trans ?_
  have m := Nat.mul_le_mul (show i+1 ≤ i+4 by omega) size
  rw [pow_succ]
  nlinarith only [m]

#print axioms smooth_reciprocal_tail
end OrdinaryDyadicSupport
