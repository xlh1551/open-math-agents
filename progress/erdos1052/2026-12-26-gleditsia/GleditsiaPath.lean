import GleditsiaSearch
import GleditsiaLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glt_walk (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4)
    (avoid : ∀ i, i≤m → znbHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (start : 2≤k) (deep : k≤m) (r : ℕ) (tp : 31≤t) (cut : k+r=t-1+22) :
    gltWalk l w t r k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  subst w
  induction r generalizing k with
  | zero =>
    rw [gltWalk,Bool.and_eq_true]
    refine ⟨cms_node bad H hl rfl start deep,?_⟩
    rw [hl,show k=t-1+22 by omega]
    exact glt_test bad H tp (by omega)
  | succ r ih =>
    rw [gltWalk,Bool.and_eq_true,Bool.or_eq_true]
    rw [cms_node bad H hl rfl start deep,avoid _ deep]
    refine ⟨rfl,?_⟩
    by_cases ke : k=m
    · subst k
      have off := H.offset
      have ou := H.ou
      left
      rw [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,znb_end bad H hl rfl⟩
    have fit := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    obtain ⟨b,bb,nb⟩ := jsn_child (y:=q-1) (show k+1≤m by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,List.any_eq_true.mpr ⟨b,bb,?_⟩⟩)
    have step := ih (k:=k+1) (by omega) (by omega) (by omega)
    unfold jsnTop jsnBottom at *
    rwa [pi,nb] at step

theorem glt_start (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60)
    (avoid : ∀ i, i≤m → znbHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (tp : 31≤t) (eq : k+1=t) :
    gltStart l k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  have res : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have off := H.offset
  have deep : k≤m := by omega
  have fit := deep.trans (nym_data bad H).2.1
  have ew : e%4∈[1,3] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨b,hb,bot⟩ := ole_pair H (by omega : 2≤k) fit deep
  obtain ⟨ready,allow⟩ := glt_gate H tp eq ew hb bot
  simp only [gltStart,eq,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨by omega,xct_cap fit (rll_cut bad H (by omega))⟩,ready⟩,
    List.any_eq_true.mpr ⟨e%4,ew,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩⟩
  rw [Bool.and_eq_true]
  refine ⟨allow,?_⟩
  rw [←bot]
  exact glt_walk bad H hl rfl avoid (by omega) deep 22 tp (by omega)

theorem glt_tree (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60)
    (avoid : ∀ i, i≤m → znbHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (tp : 31≤t) (start : 2≤k) (lt : k<t) (s : ℕ) (le : t≤k+s+1) :
    gltTree l s k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  have off := H.offset
  induction s generalizing k with
  | zero =>
    rw [gltTree,Bool.and_eq_true]
    exact ⟨ole_high bad H hl start (by omega),glt_start bad H hl avoid tp (by omega)⟩
  | succ s ih =>
    rw [gltTree,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨ole_high bad H hl start (by omega),?_⟩
    by_cases eq : k+1=t
    · exact Or.inl (glt_start bad H hl avoid tp eq)
    have fit := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,?_⟩)
    have step := ih (k:=k+1) (by omega) (by omega) (by omega)
    unfold jsnTop at *
    rwa [pi] at step

#print axioms glt_walk
#print axioms glt_start
#print axioms glt_tree

end FiveSeedForest
