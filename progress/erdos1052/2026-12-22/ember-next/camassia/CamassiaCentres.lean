import CamassiaSearch

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem cms_walk (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4) (avoid : ∀ i, 2 ≤ i → i ≤ m →
      cmsHit t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (start : 2≤k) (deep : k≤m) (r : ℕ) :
    cmsWalk l w t r k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  induction r generalizing k with
  | zero =>
    rw [cmsWalk]
    rw [cms_node bad H hl em start deep,avoid _ start deep]
    rfl
  | succ r ih =>
    rw [cmsWalk,Bool.and_eq_true,Bool.or_eq_true]
    rw [cms_node bad H hl em start deep,avoid _ start deep]
    refine ⟨rfl,?_⟩
    by_cases ke : k=m
    · subst k
      exact Or.inl (cms_end bad H hl em)
    have fit := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    obtain ⟨b,bb,nb⟩ := jsn_child (y:=q-1) (show k+1≤m by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,List.any_eq_true.mpr ⟨b,bb,?_⟩⟩)
    have step := ih (k:=k+1) (by omega) (by omega)
    unfold jsnTop jsnBottom at *
    rwa [pi,nb] at step

theorem cms_hit (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (check : cmsAll (e%4) t=true) : ∃ i, 2 ≤ i ∧ i ≤ m ∧
      cmsHit t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=true := by
  by_contra! avoid
  have no : ∀ i, 2 ≤ i → i ≤ m →
      cmsHit t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false := by
    intro i lo hi
    simpa using avoid i lo hi
  obtain ⟨lo,hi,nb⟩ := yus_seed H
  have phase := (nym_data bad H).2.2
  let b := bayHeight d%60/4
  let i := jsnTop d (bayWidth d) (bayHeight d) 2-4
  have lt : b<15 := by unfold b;omega
  have hl : 4*b+1=bayHeight d%60 := by unfold b;omega
  have il : i<4 := by unfold i;omega
  have eq : 4+i=jsnTop d (bayWidth d) (bayHeight d) 2 := by unfold i;omega
  have deep := H.deep
  have path := cms_walk bad H hl (rfl : e%4=e%4) no (le_refl 2) (by omega) 113
  rw [cmsAll,List.all_eq_true] at check
  have row := check b (List.mem_range.mpr lt)
  have col := List.all_eq_true.mp row i (List.mem_range.mpr il)
  have hit := List.all_eq_true.mp col _ (List.mem_range.mpr nb)
  rw [eq,path] at hit
  contradiction

theorem cms_centres (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (row : t=11 ∧ e%4=3 ∨ t=12 ∧ e%4=1) :
    (24≤m ∧ jsnTop d (bayWidth d) (bayHeight d) 24=2^24 ∧ (q-1)/2^u=2^(t-3)) ∨
    (t=11 ∧ 56≤m ∧ jsnTop d (bayWidth d) (bayHeight d) 56=31*2^52 ∧ (q-1)/2^u=961) := by
  have check : cmsAll (e%4) t=true := by
    rcases row with ⟨rfl,w⟩|⟨rfl,w⟩
    · rw [w];exact cms_eleven
    rw [w];exact cms_twelve
  obtain ⟨i,_,deep,hit⟩ := cms_hit bad H check
  simp only [cmsHit,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
  have off := H.offset
  have cut : m-i+(i+1-t)=u := by rcases hit with h|h <;> omega
  rw [jsnBottom,Nat.div_div_eq_div_mul,←pow_add,cut] at hit
  rcases hit with ⟨⟨rfl,p⟩,n⟩|⟨⟨⟨eq,rfl⟩,p⟩,n⟩
  · exact Or.inl ⟨deep,p,n⟩
  exact Or.inr ⟨eq,deep,p,n⟩

#print axioms cms_walk
#print axioms cms_hit
#print axioms cms_centres

end FiveSeedForest
