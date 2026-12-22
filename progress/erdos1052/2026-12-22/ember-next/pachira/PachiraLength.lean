import OenotheraSearch

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pac_node (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (small : t≤9) (hl : l=bayHeight d%60) (em : w=e%4)
    (before : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (after : jsnTop d (bayWidth d) (bayHeight d) (a+1)=2^(a+1)+1)
    (start : 8≤k) (deep : k≤m) :
    oenNode l w t a k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  have fit := (nym_data bad H).2.1
  rw [oenNode,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨⟨jsn_test H em small start deep (by omega),nym_high bad H hl deep⟩,?_⟩,?_⟩
  · by_cases ke : k=a
    · simp [ke,before]
    simp [ke]
  by_cases ke : k=a+1
  · simp [ke,after]
  simp [ke]

theorem pac_walk (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (small : t≤9) (hl : l=bayHeight d%60) (em : w=e%4)
    (before : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (after : jsnTop d (bayWidth d) (bayHeight d) (a+1)=2^(a+1)+1)
    (start : 8≤k) (deep : k≤m) (r : ℕ) :
    oenWalk l w t a r k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  induction r generalizing k with
  | zero =>
    rw [oenWalk]
    exact pac_node bad H small hl em before after start deep
  | succ r ih =>
    rw [oenWalk,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨pac_node bad H small hl em before after start deep,?_⟩
    by_cases ke : k=m
    · subst k
      exact Or.inl (nym_end H hl em small)
    have fit := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    obtain ⟨b,bb,nb⟩ := jsn_child (y:=q-1) (show k+1≤m by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,List.any_eq_true.mpr ⟨b,bb,?_⟩⟩)
    have step := ih (k:=k+1) (by omega) (by omega)
    unfold jsnTop jsnBottom at *
    rwa [pi,nb] at step

theorem pac_checks (H : EndiveRecord e d j h u g m t f x q)
    (small : t≤9) (short : a=8 ∨ a=12) : oenAll (e%4) t a=true := by
  rcases (lcd_table H small).2 with ⟨hw,ht⟩|⟨hw,ht|ht⟩
  · rw [hw,ht]
    rcases short with rfl|rfl
    · exact oen_eight_eight
    exact oen_eight_twelve
  · rw [hw,ht]
    rcases short with rfl|rfl
    · exact oen_three_eight
    exact oen_three_twelve
  rw [hw,ht]
  rcases short with rfl|rfl
  · exact oen_seven_eight
  exact oen_seven_twelve

theorem pac_long (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (small : t≤9) (ap : 8≤a) (dv : 4∣a)
    (before : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (after : jsnTop d (bayWidth d) (bayHeight d) (a+1)=2^(a+1)+1) :
    16≤a := by
  by_contra! short
  have check := pac_checks H small (by omega : a=8 ∨ a=12)
  have phase := (nym_data bad H).2.2
  let b := bayHeight d%60/4
  have lt : b<15 := by unfold b;omega
  have hl : 4*b+1=bayHeight d%60 := by unfold b;omega
  have path := pac_walk bad H small hl rfl before after le_rfl H.deep 42
  have eq : jsnBottom q m 8=64 := (lcd_table H small).1
  rw [mnd_head H small,eq] at path
  rw [oenAll,List.all_eq_true] at check
  have hit := check b (List.mem_range.mpr lt)
  rw [path] at hit
  contradiction

theorem pac_start (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (small : t≤9) :
    ∃ a, 16≤a ∧ a+1≤bayWidth d-bayHeight d ∧ 4∣a ∧
      jsnTop d (bayWidth d) (bayHeight d) a=2^a ∧
      jsnTop d (bayWidth d) (bayHeight d) (a+1)=2^(a+1)+1 := by
  obtain ⟨a,ap,room,dv,pre,post⟩ := mnd_run H small
  exact ⟨a,pac_long bad H small ap dv pre post,room,dv,pre,post⟩

#print axioms pac_node
#print axioms pac_walk
#print axioms pac_checks
#print axioms pac_long
#print axioms pac_start

end FiveSeedForest
