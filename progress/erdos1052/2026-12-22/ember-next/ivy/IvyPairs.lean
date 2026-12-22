import IvyInput

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem ivy_pairs (V : Finset ℕ) (color : ℕ → ℕ)
    (maps : ∀i : ℕ,i<n → color i∈V) (size : 4*V.card≤n) :
    ∃P : Finset (ℕ × ℕ), 3*n≤P.card ∧ ∀z∈P,z.1<n ∧ z.2<n ∧ color z.1=color z.2 := by
  let F := fun v => (range n).filter fun i => color i=v
  let T := fun v => F v ×ˢ F v
  have disj : (V : Set ℕ).PairwiseDisjoint T := by
    intro v _ w _ ne
    refine Finset.disjoint_left.mpr ?_
    intro z zv zw
    exact ne ((mem_filter.mp (mem_product.mp zv).1).2.symm.trans
      (mem_filter.mp (mem_product.mp zw).1).2)
  refine ⟨V.biUnion T,?_,?_⟩
  · have total : ∑v∈V,(F v).card=n := by
      have h : (↑(range n) : Set ℕ).MapsTo color V :=
        fun i hi => maps i (mem_range.mp hi)
      exact (card_eq_sum_card_fiberwise h).symm.trans (card_range _)
    have bound : ∑v∈V,4*(F v).card ≤ ∑v∈V,((T v).card+4) := by
      apply sum_le_sum
      intro v _
      simp only [T,card_product]
      have arith : ∀t : ℕ, 4*t≤t*t+4 := by
        intro t
        by_cases h : t≤2
        · interval_cases t <;> decide
        nlinarith only [Nat.mul_le_mul_left (t-2) (show 2≤t by omega),Nat.sub_add_cancel (by omega : 2≤t)]
      exact arith _
    rw [←mul_sum,total,sum_add_distrib,sum_const,smul_eq_mul] at bound
    rw [card_biUnion disj]
    omega
  intro z hz
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hz
  obtain ⟨i,j⟩ := mem_product.mp hv
  obtain ⟨il,ic⟩ := mem_filter.mp i
  obtain ⟨jl,jc⟩ := mem_filter.mp j
  exact ⟨mem_range.mp il,mem_range.mp jl,ic.trans jc.symm⟩

theorem ivy_four (V : Finset ℕ) (color : ℕ → ℕ) (pos : 0<n)
    (maps : ∀i : ℕ,i<n → color i∈V) (size : 4*V.card≤n) :
    ∃i k p : ℕ,0<k ∧ 0<p ∧ i+k+p<n ∧ color i=color (i+k) ∧ color (i+p)=color (i+k+p) := by
  obtain ⟨P,card,hit⟩ := ivy_pairs V color maps size
  let code := fun z : ℕ × ℕ => if z.1=z.2 then z.1 else z.2+2*n-z.1-1
  have sends : (P : Set (ℕ × ℕ)).MapsTo code (range (3*n-1)) := by
    intro z hz
    obtain ⟨a,b,_⟩ := hit z hz
    apply mem_range.mpr
    unfold code
    split <;> omega
  obtain ⟨⟨i,j⟩,hi,⟨r,s⟩,hr,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show (range (3*n-1)).card<P.card by rw [card_range];omega) sends
  obtain ⟨il,jl,ic⟩ := hit _ hi
  obtain ⟨rl,sl,rc⟩ := hit _ hr
  simp only [code,Prod.mk.injEq,ne_eq] at il jl rl sl ic rc ne eq
  have relation : i+s=j+r ∧ i≠j ∧ i≠r := by split_ifs at eq <;> omega
  rcases lt_or_gt_of_ne relation.2.1 with a|a <;> rcases lt_or_gt_of_ne relation.2.2 with b|b
  · exact ⟨i,j-i,r-i,by omega,by omega,by omega,by rw [show i+(j-i)=j by omega];exact ic,
      by rw [show i+(r-i)=r by omega,show i+(j-i)+(r-i)=s by omega];exact rc⟩
  · exact ⟨r,s-r,i-r,by omega,by omega,by omega,by rw [show r+(s-r)=s by omega];exact rc,
      by rw [show r+(i-r)=i by omega,show r+(s-r)+(i-r)=j by omega];exact ic⟩
  · exact ⟨j,i-j,s-j,by omega,by omega,by omega,by rw [show j+(i-j)=i by omega];exact ic.symm,
      by rw [show j+(s-j)=s by omega,show j+(i-j)+(s-j)=r by omega];exact rc.symm⟩
  exact ⟨s,r-s,j-s,by omega,by omega,by omega,by rw [show s+(r-s)=r by omega];exact rc.symm,
    by rw [show s+(j-s)=j by omega,show s+(r-s)+(j-s)=i by omega];exact ic.symm⟩

#print axioms ivy_pairs
#print axioms ivy_four

end FiveSeedForest
