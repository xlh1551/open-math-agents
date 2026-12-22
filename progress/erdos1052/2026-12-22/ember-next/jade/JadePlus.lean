import JadeScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jade_plus (H : PeonyLower e d j h u q) (ep : e.Prime) (odd : Odd e)
    (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4)
    (dv : 120*e∣d-1) (choice : e%8=1 ∨ e%8=7) (sign : 2^(e/2) ≡ 1 [MOD e]) :
    ∃k, 2^((u+3)/2)+q+e*k=3+2^u ∧ e*k<2^u ∧
       ((e%8=1 ∧ k%120=90) ∨ (e%8=7 ∧ k%8=6 ∧ ¬3∣k)) := by
  obtain ⟨lo,bound,eight,veight,big⟩ := jade_scale large cap old
  obtain ⟨dm,dm15,d8⟩ := jade_small_mod dv (by have := H.big;omega)
  have q8 := fern_eight d8 H.first (by omega)
  have mod := jade_pos H odd dm sign
  obtain ⟨k,_,eq⟩ := jade_difference (by omega) mod
  have k8 := jade_eight (k:=k) odd (by omega)
  refine ⟨k,eq,by omega,?_⟩
  rcases choice with res|res
  · have aux := jade_pos H odd dm15 (jade_one res)
    unfold Nat.ModEq at aux
    have div := jade_cancel (k:=k) ep (by omega : 15<e) (by decide) (by omega)
    exact Or.inl ⟨res,by omega⟩
  have aux := jade_neg H odd (dm15.of_dvd (by decide : 3∣15)) (jade_three (by omega))
  unfold Nat.ModEq at aux
  have non : ¬3∣2^((u+3)/2) := fun h => by have := Nat.prime_three.dvd_of_dvd_pow h;omega
  refine Or.inr ⟨res,by omega,?_⟩
  intro h
  have := dvd_mul_of_dvd_right h e
  omega

#print axioms jade_plus

end FiveSeedForest
