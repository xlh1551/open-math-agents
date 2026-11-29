import OrdinaryDyadicSupport
namespace OrdinaryDyadicSupport
open Finset

def above (P : Finset ℕ) (j : ℕ) := P.filter (fun p => 2^j+1<p)
def tail (P : Finset ℕ) (j : ℕ) : ℚ := ∑p∈above P j,1/(p:ℚ)
def bound (E j : ℕ) : ℚ := 2*(((j:ℚ)+2)*(E+j+4)+2)/2^j

private theorem step_bound (E j : ℕ) :
    ((j:ℚ)+1)*(E+j+3)/2^j+bound E (j+1)=bound E j := by
  unfold bound
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem reciprocal_tail {P C : Finset ℕ} (H : Data P C) (j : ℕ) : tail P j ≤ bound C.card j := by
  classical
  have aux (t : ℕ) : ∀ j : ℕ, (∀p∈P,p≤2^(j+t)+1) → tail P j≤bound C.card j := by
    induction t with
    | zero =>
      intro j aboveAll
      have emp : above P j=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p pm => by
        obtain ⟨mem,lt⟩ := Finset.mem_filter.mp pm
        have z := aboveAll p mem
        simp only [Nat.add_zero] at z
        omega
      simp only [tail,emp,Finset.sum_empty]
      unfold bound
      positivity
    | succ t ih =>
      intro j limit
      let D := (above P j).filter (fun p => p≤2^(j+1)+1)
      have rest := ih (j+1) (by rw [show j+1+t=j+(t+1) by omega];exact limit)
      have dsub : D⊆below P (j+1) := fun p dp => by
        obtain ⟨pp,le⟩ := mem_filter.mp dp
        exact mem_filter.mpr ⟨(mem_filter.mp pp).1,le⟩
      have ct := (card_le_card dsub).trans (dyadic_count H (j+1))
      have piece : ∑p∈D,(1/(p:ℚ)) ≤ ((j:ℚ)+1)*(C.card+j+3)/2^j := by
        calc ∑p∈D,(1/(p:ℚ)) ≤ ∑_p∈D,(1/(2:ℚ)^j) := by
               apply sum_le_sum
               intro p dp
               have lower := (mem_filter.mp (mem_filter.mp dp).1).2
               exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2^j≤p by omega))
             _ = (D.card:ℚ)/2^j := by simp [div_eq_mul_inv]
             _ ≤ _ := by
               apply div_le_div_of_nonneg_right _ (by positivity)
               exact_mod_cast (by omega : D.card≤(j+1)*(C.card+j+3))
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
      exact (add_le_add piece rest).trans_eq (step_bound C.card j)
  let t := P.sup id
  apply aux t j
  intro p pm
  have le : p≤t := le_sup (f:=id) pm
  have grow := Nat.lt_two_pow_self (n:=j+t)
  omega

theorem tail_small {P C : Finset ℕ} (H : Data P C) (j D : ℕ) (j16 : 16≤j)
    (ce : C.card≤j) (size : 16*D≤j) (dp : 0<D) : tail P j < 1/(D:ℚ) := by
  have cube (k : ℕ) (big : 16≤k) : k^3≤2^k := by
    induction k,big using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ (2:ℕ)]
      have hh := Nat.mul_le_mul_right (k^2) hk
      have h1 := Nat.mul_le_mul_right k (show 1≤k by omega)
      nlinarith only [hh,h1,hk,ih]
  have lower := cube j j16
  refine (reciprocal_tail H j).trans_lt ?_
  unfold bound
  rw [div_lt_div_iff₀ (by positivity) (by exact_mod_cast dp)]
  push_cast
  have hi : 2*((j+2)*(C.card+j+4)+2)*D < 2^j := by
    have J : 0<j := by omega
    have a : j+2≤2*j := by omega
    have b : C.card+j+4≤3*j := by omega
    have mul := Nat.mul_le_mul a b
    have mult := Nat.mul_le_mul_right D mul
    have d := Nat.mul_le_mul_right (j*j) size
    nlinarith only [mult,d,lower,dp,J,j16,size,Nat.mul_le_mul_right j j16,Nat.mul_le_mul_right D j16]
  exact_mod_cast (by simpa using hi)

#print axioms reciprocal_tail
#print axioms tail_small
end OrdinaryDyadicSupport
