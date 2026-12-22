import JadePlus

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jade_minus (H : PeonyLower e d j h u q) (ep : e.Prime) (odd : Odd e)
    (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4)
    (dv : 120*e∣d-1) (choice : e%8=3 ∨ e%8=5) (sign : 2^(e/2)+1 ≡ 0 [MOD e]) :
    ∃k, q+e*k=3+2^u+2^((u+3)/2) ∧ 16*(e*k)≤17*2^u ∧
      (9≤e+4-4*h → e*k<2^u) ∧
      ((e%8=3 ∧ k%24=6) ∨ (e%8=5 ∧ k%40=10)) := by
  obtain ⟨lo,bound,eight,veight,big⟩ := jade_scale large cap old
  obtain ⟨dm,dm15,d8⟩ := jade_small_mod dv (by have := H.big;omega)
  have q8 := fern_eight d8 H.first (by omega)
  have mod := jade_neg H odd dm sign
  obtain ⟨k,_,eq⟩ := jade_difference (by omega) mod
  have k8 := jade_eight (k:=k) odd (by omega)
  refine ⟨k,eq,by omega,fun gap => by have := jade_lift H gap;omega,?_⟩
  rcases choice with res|res
  · have aux := jade_neg H odd (dm15.of_dvd (by decide : 3∣15)) (jade_three (by omega))
    unfold Nat.ModEq at aux
    have div := jade_cancel (k:=k) ep (by omega : 3<e) (by decide) (by omega)
    exact Or.inl ⟨res,by omega⟩
  have aux := jade_neg H odd (dm15.of_dvd (by decide : 5∣15)) (jade_five res)
  unfold Nat.ModEq at aux
  have div := jade_cancel (k:=k) ep (by omega : 5<e) (by decide) (by omega)
  exact Or.inr ⟨res,by omega⟩

#print axioms jade_minus

end FiveSeedForest
