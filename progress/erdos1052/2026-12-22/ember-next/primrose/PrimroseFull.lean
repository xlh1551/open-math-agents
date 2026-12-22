import PrimroseSweep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {ξ δ : ℤ} {J : ℕ}

theorem primrose_order (H : Osmanthus D G T l) :
    ∀ h : ℕ, 0<h → h<T → ¬D∣2^(l*h)-1 := by
  intro h hp ht dv
  exact ht.not_ge (Nat.le_of_dvd hp ((H.order h hp).mp dv))

theorem primrose_large (legal : Ivy (d-1)) (H : Osmanthus D G T l)
    (large : 8≤T) (room : a+l*T+3≤J)
    (states : ∀ i<T, ∃ z : ℕ, Primrose D d J ξ (a+l*i) z) : False := by
  have gd : G∣D := ⟨T,H.shape⟩
  have og := H.odd.of_dvd_nat gd
  have ex : ∀ i : ℕ, ∃ z : ℕ, i<T → Primrose D d J ξ (a+l*i) z := by
    intro i
    by_cases it : i<T
    · obtain ⟨z,st⟩ := states i it
      exact ⟨z,fun _ => st⟩
    exact ⟨0,fun h => (it h).elim⟩
  choose f hf using ex
  have bd : ∀ i<T, f i<G*T := by
    intro i hi
    rw [←H.shape]
    exact (hf i hi).bound
  have same : ∀ i<T, ∀ j<T, f i ≡ f j [MOD G] := by
    intro i hi j hj
    exact primrose_residue H.odd gd H.base (hf i hi) (hf j hj)
  have diff : ∀ i j : ℕ, i<j → j<T → f i≠f j := by
    intro i j lt jt eq
    have step := hf i (lt.trans jt)
    rw [eq] at step
    exact primrose_separate H.odd (primrose_order H) step (hf j jt) lt jt
  obtain ⟨i,it,hit⟩ := primrose_eight og large (primrose_cover og.pos bd same diff) D
  have := Nat.mul_le_mul_left l it.le
  exact primrose_forbidden legal H.odd (hf i it) (by omega) hit

theorem primrose_full (legal : Ivy (d-1)) (H : Osmanthus D G T l)
    (big : 1<D) (dp : 0<d) (cop : D.Coprime ξ.natAbs)
    (inv : (D:ℤ)*d ≡ ξ [ZMOD 2^J]) (sz : ξ.natAbs<2^a)
    (large : 8≤T) : J<a+l*T+3 := by
  by_contra! room
  apply primrose_large legal H large room (ξ:=ξ)
  intro i it
  have := Nat.mul_le_mul_left l it.le
  exact primrose_choose big dp cop inv
    (sz.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)

#print axioms primrose_order
#print axioms primrose_large
#print axioms primrose_full

end FiveSeedForest
