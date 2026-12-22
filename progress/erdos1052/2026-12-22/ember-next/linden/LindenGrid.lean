import IvyDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem linden_grid (V : Finset ℕ) (C : ℕ → ℕ → ℕ) (pos : 0<n)
    (maps : ∀i j : ℕ,i<n → j<n → C i j∈V) (size : 4*V.card≤n) :
    ∃i j a b : ℕ,0<a ∧ 0<b ∧ i+a<n ∧ j+b<n ∧
      C i j=C i (j+b) ∧ C (i+a) j=C (i+a) (j+b) := by
  let S := range n
  let D := S.image fun i => (i,i)
  let T := fun i => ((S ×ˢ S).filter fun z => C i z.1=C i z.2) \ D
  have large : ∀i∈S,2*n≤(T i).card := by
    intro i hi
    obtain ⟨P,card,hit⟩ := ivy_pairs V (C i) (fun j hj => maps i j (mem_range.mp hi) hj) size
    have sub : P⊆(S ×ˢ S).filter fun z => C i z.1=C i z.2 := by
      intro z hz
      obtain ⟨a,b,c⟩ := hit z hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr a,mem_range.mpr b⟩,c⟩
    have lim : D.card≤n := card_image_le.trans (card_range n).le
    have := card_le_card sub
    unfold T
    apply le_trans _ (le_card_sdiff _ _)
    omega
  have common : ∃i k, i∈S ∧ k∈S ∧ i<k ∧ ∃z,z∈T i ∧ z∈T k := by
    by_contra no
    have dj : (S : Set ℕ).PairwiseDisjoint T := by
      intro i hi k hk ne
      refine Finset.disjoint_left.mpr ?_
      intro z zi zk
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact no ⟨i,k,hi,hk,lt,z,zi,zk⟩
      exact no ⟨k,i,hk,hi,lt,z,zk,zi⟩
    have sub : S.biUnion T ⊆ S ×ˢ S := by
      intro z hz
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp (mem_sdiff.mp h).1).1
    have small := card_le_card sub
    rw [card_biUnion dj,card_product] at small
    have bad := (sum_le_sum large).trans small
    rw [sum_const,smul_eq_mul,show S.card=n from card_range _] at bad
    have := Nat.le_of_mul_le_mul_left bad pos
    omega
  obtain ⟨i,k,_,hk,ik,⟨j,l⟩,a,b⟩ := common
  obtain ⟨m,ne⟩ := mem_sdiff.mp a
  obtain ⟨jj,ll⟩ := mem_product.mp (mem_filter.mp m).1
  have eq1 : C i j=C i l := (mem_filter.mp m).2
  have eq2 : C k j=C k l := (mem_filter.mp (mem_sdiff.mp b).1).2
  have diff : j≠l := by
    intro h
    subst l
    exact ne (mem_image_of_mem _ jj)
  have := mem_range.mp hk
  have := mem_range.mp jj
  have := mem_range.mp ll
  rcases lt_or_gt_of_ne diff with jl|jl
  · refine ⟨i,j,k-i,l-j,by omega,by omega,by omega,by omega,?_⟩
    rw [show i+(k-i)=k by omega,show j+(l-j)=l by omega]
    exact ⟨eq1,eq2⟩
  refine ⟨i,l,k-i,j-l,by omega,by omega,by omega,by omega,?_⟩
  rw [show i+(k-i)=k by omega,show l+(j-l)=j by omega]
  exact ⟨eq1.symm,eq2.symm⟩

#print axioms linden_grid

end FiveSeedForest
