import YulaniaSuffix
import YulaniaExceptions

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yul_end (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4) :
    yulEnd l w t m (jsnBottom q m m)=true := by
  rw [yulEnd,Bool.and_eq_true]
  refine ⟨ole_end bad H hl em,?_⟩
  rw [Bool.not_eq_true']
  by_contra! no
  have hit : (t == 27 && m == 29 && jsnBottom q m m == 528905288)=true := by simpa [and_assoc] using no
  simp only [Bool.and_eq_true,beq_iff_eq] at hit
  exact yul_endpoint bad H hit.1.1 hit.1.2 hit.2

theorem yul_walk (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4)
    (avoid : ∀ i, i≤m → yulHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (start : 2≤k) (deep : k≤m) (r : ℕ) :
    yulWalk l w t r k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  subst w
  induction r generalizing k with
  | zero =>
    rw [yulWalk,cms_node bad H hl rfl start deep,avoid _ deep]
    rfl
  | succ r ih =>
    rw [yulWalk,Bool.and_eq_true,Bool.or_eq_true]
    rw [cms_node bad H hl rfl start deep,avoid _ deep]
    refine ⟨rfl,?_⟩
    by_cases ke : k=m
    · subst k
      have off := H.offset
      have ou := H.ou
      left
      rw [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,yul_end bad H hl rfl⟩
    have fit := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    obtain ⟨b,bb,nb⟩ := jsn_child (y:=q-1) (show k+1≤m by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,List.any_eq_true.mpr ⟨b,bb,?_⟩⟩)
    have step := ih (k:=k+1) (by omega) (by omega)
    unfold jsnTop jsnBottom at *
    rwa [pi,nb] at step

theorem yul_start (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60)
    (avoid : ∀ i, i≤m → yulHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (tp : 27≤t) (eq : k+1=t) :
    yulStart l k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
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
  simp only [yulStart,eq,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨by omega,xct_cap fit (rll_cut bad H (by omega))⟩,
    List.any_eq_true.mpr ⟨e%4,ew,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩⟩
  rw [←bot]
  exact yul_walk bad H hl rfl avoid (by omega) deep 90

theorem yul_tree (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60)
    (avoid : ∀ i, i≤m → yulHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (tp : 27≤t) (start : 2≤k) (lt : k<t) (s : ℕ) (le : t≤k+s+1) :
    yulTree l s k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  have off := H.offset
  induction s generalizing k with
  | zero =>
    rw [yulTree,Bool.and_eq_true]
    exact ⟨ole_high bad H hl start (by omega),yul_start bad H hl avoid tp (by omega)⟩
  | succ s ih =>
    rw [yulTree,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨ole_high bad H hl start (by omega),?_⟩
    by_cases eq : k+1=t
    · exact Or.inl (yul_start bad H hl avoid tp eq)
    have fit := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,?_⟩)
    have step := ih (k:=k+1) (by omega) (by omega) (by omega)
    unfold jsnTop at *
    rwa [pi] at step

theorem yul_table (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) :
    yulAll (bayHeight d%60)=true := by
  obtain ⟨big,_,phase⟩ := nym_data bad H
  have hp : 5<bayHeight d := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h
    omega
  have prime : (bayHeight d).Prime := by
    obtain ⟨n,S,D,free,rfl,_⟩ := bad
    exact (camellia_leaf D free).2.1
  have three : ¬3∣bayHeight d := by
    intro dv
    rcases (Nat.dvd_prime prime).mp dv with a|a <;> omega
  have five : ¬5∣bayHeight d := by
    intro dv
    rcases (Nat.dvd_prime prime).mp dv with a|a <;> omega
  have table : ∀ i : Fin 60, i.val%4=1 → ¬3∣i.val → ¬5∣i.val →
      i.val=1 ∨ i.val=13 ∨ i.val=17 ∨ i.val=29 ∨ i.val=37 ∨ i.val=41 ∨ i.val=49 ∨ i.val=53 := by decide +kernel
  have h := table ⟨bayHeight d%60,by omega⟩
    (show bayHeight d%60%4=1 by omega) (show ¬3∣bayHeight d%60 by omega)
    (show ¬5∣bayHeight d%60 by omega)
  simp only at h
  rcases h with r|r|r|r|r|r|r|r <;> rw [r]
  · exact yul_search_1
  · exact yul_search_13
  · exact yul_search_17
  · exact yul_search_29
  · exact yul_search_37
  · exact yul_search_41
  · exact yul_search_49
  · exact yul_search_53

#print axioms yul_end
#print axioms yul_walk
#print axioms yul_start
#print axioms yul_tree
#print axioms yul_table

end FiveSeedForest
