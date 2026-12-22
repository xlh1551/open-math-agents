import KaleInverse

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kale_ginger (H : GingerRecord e d j h u g m q k) :
    256*q<2^u ∧ (u+3)/2+(u+3)/2=u+3 ∧
    ∃ X : ℤ, X.natAbs=2^((u+3)/2) ∧ (q:ℤ)+X+e*k=3+((2^u:ℕ):ℤ) := by
  have := H.cap
  have := H.dist
  have := H.scale
  have qt : 256*q<2^u := by
    have ht := Nat.mul_lt_mul_of_pos_left H.upper (show 0<2^8 by decide)
    rw [←pow_add] at ht
    exact ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have split := H.witness.lower.split
  have oe : e%2=1 := by rcases H.witness.eq with ⟨a,_⟩|⟨a,_⟩ <;> omega
  refine ⟨qt,by omega,?_⟩
  rcases H.witness.eq with ⟨_,a⟩|⟨_,a⟩
  · exact ⟨((2^((u+3)/2):ℕ):ℤ),by simp,by rw [←Int.natCast_mul];omega⟩
  exact ⟨-((2^((u+3)/2):ℕ):ℤ),by simp,by rw [←Int.natCast_mul];omega⟩

theorem kale_room (H : GingerRecord e d j h u g m q k)
    (hs : 15≤Nat.log 2 e) : Nat.log 2 e+Nat.log 2 e≤j := by
  have := H.witness.lower.ha
  have := H.grade
  have := H.cap
  have ep : 0<e := by have := H.witness.lower.split; have := H.far;omega
  have := (vervain_log_growth hs).trans (Nat.pow_log_le_self 2 ep.ne')
  omega

theorem kale_unit (H : GingerRecord e d j h u g m q k) {P X : ℤ}
    (xv : X.natAbs=2^((u+3)/2)) (pn : P≠0)
    (inv : P*((q:ℤ)+X) ≡ 1 [ZMOD 2^(Nat.log 2 e)]) :
    4*Nat.log 2 e<3*u+8*Nat.log 2 P.natAbs+21 := by
  by_contra! room
  obtain ⟨qt,eq,_⟩ := kale_ginger H
  have := H.dist
  have := H.far
  have L := H.witness.lower
  exact kale_inverse (by have := L.big;omega : 0<d) (wattle_ivy H.witness.path)
    L.main H.far eq qt xv pn (by omega) (kale_room H (by omega)) (by omega) inv

#print axioms kale_ginger
#print axioms kale_room
#print axioms kale_unit

end FiveSeedForest
