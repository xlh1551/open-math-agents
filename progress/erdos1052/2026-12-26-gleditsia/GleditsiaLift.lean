import GleditsiaLists

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glt_lift {S T : List (ℕ × ℕ)} (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 31≤t) (le : i+s≤64)
    (seven : ((d-1)%7,((d-1)/2^u)%7) ∈ S)
    (thirteen : ((d-1)%13,((d-1)/2^u)%13) ∈ T) :
    gltLift ((q-1)/2^u) (((d-1)/2^u)%15) s i ((d-1)%2^i) (((d-1)/2^u)%2^i) S T=true := by
  induction s generalizing i S T with
  | zero =>
    rw [gltLift]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨glt_node bad H tp le,glt_populated seven⟩,glt_populated thirteen⟩,
      arb_possible bad (by decide : Nat.Prime 11) (by decide) (by decide) i⟩
  | succ s ih =>
    rw [gltLift]
    simp only [Bool.and_eq_true]
    obtain ⟨c,hc,ec⟩ := lav_child (d-1) i
    obtain ⟨b,hb,eb⟩ := lav_child ((d-1)/2^u) i
    rw [mul_comm (2^i) c] at ec
    rw [mul_comm (2^i) b] at eb
    refine ⟨⟨⟨glt_node bad H tp (by omega),glt_populated seven⟩,glt_populated thirteen⟩,
      List.any_eq_true.mpr ⟨c,hc,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩⟩
    have step := ih (i:=i+1) (by omega)
      (glt_trim bad (by decide : Nat.Prime 7) (by decide) (by decide) seven (i+1))
      (glt_trim bad (by decide : Nat.Prime 13) (by decide) (by decide) thirteen (i+1))
    rwa [ec,eb] at step

theorem glt_test (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 31≤t) (deep : t-1+L≤m) :
    gltTest (bayHeight d%60) (e%4) t L (jsnBottom q m (t-1+L))=true := by
  have seven := glt_pairs bad H tp deep rfl (by decide : Nat.Prime 7)
    (by decide) (by decide) (by decide)
  have thirteen := glt_pairs bad H tp deep rfl (by decide : Nat.Prime 13)
    (by decide) (by decide) (by decide)
  have hit := glt_lift (s:=64) (i:=0) bad H tp (by decide) seven thirteen
  rw [gltTest,gltY,glt_cut H tp deep rfl,cms_low H rfl]
  simpa only [pow_zero,Nat.mod_one] using hit

#print axioms glt_lift
#print axioms glt_test

end FiveSeedForest
