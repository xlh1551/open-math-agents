import OrdinaryUniformTail
import OrdinaryFibreFloor
namespace OrdinaryDyadicSupport
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

def component (n p : ℕ) := p^n.factorization p
def components (n : ℕ) := n.primeFactors.image (component n)

theorem component_injective (n : ℕ) : Set.InjOn (component n) n.primeFactors := by
  intro p pm q qm eq
  have pp := Nat.prime_of_mem_primeFactors pm
  have pq := Nat.prime_of_mem_primeFactors qm
  have ep := pp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp pm).2.2 (Nat.dvd_of_mem_primeFactors pm)
  have dv : p∣component n p := dvd_pow_self p ep.ne'
  rw [eq] at dv
  exact (Nat.prime_dvd_prime_iff_eq pp pq).mp (pp.dvd_of_dvd_pow dv)

theorem component_pos {n q : ℕ} (qm : q∈components n) : 0<q := by
  obtain ⟨p,pm,rfl⟩ := mem_image.mp qm
  exact pow_pos (Nat.prime_of_mem_primeFactors pm).pos _

theorem component_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏q∈components n,(1+1/(q:ℚ))=2 := by
  classical
  unfold components
  rw [prod_image (component_injective n)]
  have fmt (p : ℕ) (pm : p∈n.primeFactors) : 1+1/(component n p:ℚ)=((component n p:ℚ)+1)/(component n p:ℚ) := by
    have h : (component n p:ℚ)≠0 := by exact_mod_cast (component_pos (n:=n) (mem_image.mpr ⟨p,pm,rfl⟩)).ne'
    field_simp
  rw [prod_congr rfl fmt,prod_div_distrib]
  apply (div_eq_iff (prod_ne_zero_iff.mpr fun p pm => by
    exact_mod_cast (component_pos (n:=n) (mem_image.mpr ⟨p,pm,rfl⟩)).ne')).mpr
  have bal := (prod_eq_two_mul hn).trans (congrArg (2*·) (prod_primeFactors_pow_self hn.2.ne').symm)
  simp only [Nat.add_comm 1] at bal
  exact_mod_cast bal

def componentCutoff (r D : ℕ) := uniformCutoff r (2*D) + 2*D*(r+1)

/-- Uniform tightness also holds for the reciprocal sum over actual prime-power
components, including the binary component and all repeated odd primes. -/
theorem component_tail {n r D j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rank : (repeatedSupport n).card≤r) (dp : 0<D) (large : componentCutoff r D≤j) :
    tail (components n) j < 1/(D:ℚ) := by
  classical
  let Q := components n
  let S := simpleSupport n
  let X := (exceptionalSupport n).image (component n)
  have sub : Q⊆S∪X := by
    intro q qm
    obtain ⟨p,pm,rfl⟩ := mem_image.mp qm
    by_cases p2 : p=2
    · exact mem_union_right _ (mem_image.mpr ⟨p,mem_insert.mpr (Or.inl p2),rfl⟩)
    by_cases simp1 : n.factorization p=1
    · apply mem_union_left
      rw [component,simp1,pow_one]
      exact mem_filter.mpr ⟨pm,p2,simp1⟩
    · have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
      exact mem_union_right _ (mem_image.mpr ⟨p,mem_insert_of_mem (mem_filter.mpr ⟨pm,p2,by omega⟩),rfl⟩)
  let A := above Q j
  let Y := A \ above S j
  have xs : Y⊆X := by
    intro q qm
    obtain ⟨qh,ns⟩ := mem_sdiff.mp qm
    obtain ⟨qp,low⟩ := mem_filter.mp qh
    exact (mem_union.mp (sub qp)).resolve_left fun qs => ns (mem_filter.mpr ⟨qs,low⟩)
  have xc : Y.card ≤ r+1 := (card_le_card xs).trans (card_image_le.trans (by rw [exceptional_card];omega))
  have jj : uniformCutoff r (2*D)+2*D*(r+1)≤j := large
  have cut := uniform_small hn rank (D:=2*D) (by omega) (j:=j) (by omega)
  have denom : 2*D*(r+1)≤2^j := (show 2*D*(r+1)≤j by omega).trans Nat.lt_two_pow_self.le
  have extra : ∑q∈Y,1/(q:ℚ) ≤ 1/(2*D:ℚ) := by
    calc _ ≤ ∑_q∈Y,(1/(2:ℚ)^j) := by
           apply sum_le_sum
           intro q qm
           have low := (mem_filter.mp (mem_sdiff.mp qm).1).2
           exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2^j≤q by omega))
         _ = (Y.card:ℚ)/2^j := by simp [div_eq_mul_inv]
         _ ≤ _ := by
           rw [div_le_div_iff₀ (by positivity) (by positivity)]
           have u := (Nat.mul_le_mul_left (2*D) xc).trans denom
           exact_mod_cast (by simpa only [Nat.mul_comm,one_mul] using u)
  have cover : A⊆(above S j) ∪ Y := by
    intro q qm
    by_cases yes : q∈above S j
    · exact mem_union_left _ yes
    · exact mem_union_right _ (mem_sdiff.mpr ⟨qm,yes⟩)
  have dis : Disjoint (above S j) Y := disjoint_left.mpr fun q s y => (mem_sdiff.mp y).2 s
  have cmp := sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => 1/(q:ℚ)) cover (by intros;positivity)
  rw [sum_union dis] at cmp
  change (∑q∈A,1/(q:ℚ)) < _
  change (∑q∈above S j,1/(q:ℚ)) < _ at cut
  push_cast at cut
  have combine := (add_lt_add_of_lt_of_le cut extra)
  have eq : (1:ℚ)/(2*D)+1/(2*D)=1/D := by
    have dpos : 0<(D:ℚ) := by exact_mod_cast dp
    field_simp
    <;> ring
  exact cmp.trans_lt (combine.trans_eq eq)

#print axioms component_mass
#print axioms component_tail
end OrdinaryDyadicSupport
