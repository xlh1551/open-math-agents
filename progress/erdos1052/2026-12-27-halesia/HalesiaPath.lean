import HalesiaSearch

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hls_walk (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4)
    (avoid : ∀ i, i≤m → znbHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (start : 2≤k) (deep : k≤m) (front : t≤k+1) (r : ℕ) (tp : 34≤t) (cut : k+r=t-1+hlsLength t) :
    hlsWalk l w t r k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  subst w
  induction r generalizing k with
  | zero =>
    rw [hlsWalk,Bool.and_eq_true]
    refine ⟨hls_node bad H hl rfl start deep,?_⟩
    rw [hl,show k=t-1+hlsLength t by omega]
    exact glt_test bad H (by omega) (by omega)
  | succ r ih =>
    rw [hlsWalk,Bool.and_eq_true,Bool.or_eq_true]
    rw [hls_node bad H hl rfl start deep,avoid _ deep]
    refine ⟨rfl,?_⟩
    by_cases ke : k=m
    · subst k
      have off := H.offset
      have ou := H.ou
      left
      rw [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,znb_end bad H hl rfl⟩
    obtain ⟨i,ii,b,bb,pi,nb⟩ := hls_children bad H hl rfl start front (by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,List.any_eq_true.mpr ⟨b,bb,?_⟩⟩)
    have step := ih (k:=k+1) (by omega) (by omega) (by omega) (by omega)
    rwa [pi,nb] at step

theorem hls_start (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60)
    (avoid : ∀ i, i≤m → znbHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (tp : 34≤t) (eq : k+1=t) :
    hlsStart l k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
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
  obtain ⟨ready,allow⟩ := glt_gate H (by omega) eq ew hb bot
  simp only [hlsStart,eq,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨by omega,xct_cap fit (rll_cut bad H (by omega))⟩,ready⟩,
    List.any_eq_true.mpr ⟨e%4,ew,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩⟩
  rw [Bool.and_eq_true]
  refine ⟨allow,?_⟩
  rw [←bot]
  exact hls_walk bad H hl rfl avoid (by omega) deep (by omega) (hlsLength t) tp (by omega)

#print axioms hls_walk
#print axioms hls_start

end FiveSeedForest
