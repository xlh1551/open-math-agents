import PrimroseSmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {ξ δ : ℤ} {J : ℕ}

theorem primrose_count {S : Finset ℕ} (odd : Odd D) (big : 1<D)
    (dp : 0<d) (cop : D.Coprime ξ.natAbs) (inv : (D:ℤ)*d ≡ ξ [ZMOD 2^J])
    (sz : ξ.natAbs<2^a) (gd : G∣D) (base : G∣2^l-1) (bd : D≤G*2^m)
    (order : ∀ h : ℕ, 0<h → h<T → ¬D∣2^(l*h)-1)
    (words : ∀ i : ℕ, (d-1)/2^i%2^m∈S)
    (room : a+l*S.card+m≤J) : T≤S.card := by
  by_contra! many
  let f := fun i : ℕ => (d-1)/2^(a+l*i)%2^m
  have fit (i : ℕ) (hi : i∈range (S.card+1)) : a+l*i+m≤J := by
    have := Nat.mul_le_mul_left l (Nat.le_of_lt_succ (mem_range.mp hi))
    omega
  have state (i : ℕ) (hi : i∈range (S.card+1)) :
      ∃ z : ℕ, Primrose D d J ξ (a+l*i) z :=
    primrose_choose big dp cop inv (sz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      (by have := fit i hi;omega)
  have diff (i j : ℕ) (hi : i∈range (S.card+1)) (hj : j∈range (S.card+1))
      (lt : i<j) (same : f i=f j) : False := by
    obtain ⟨x,hx⟩ := state i hi
    obtain ⟨y,hy⟩ := state j hj
    have eq := primrose_repeat odd gd base bd hx hy (fit i hi) (fit j hj) same
    subst y
    exact primrose_separate odd order hx hy lt (by have := mem_range.mp hj;omega)
  have bound : (range (S.card+1)).card≤S.card := by
    apply card_le_card_of_injOn f
    · intro i _
      exact words _
    intro i hi j hj eq
    exact le_antisymm (not_lt.mp (fun h => diff j i hj hi h eq.symm))
      (not_lt.mp (fun h => diff i j hi hj h eq))
  rw [card_range] at bound
  omega

theorem primrose_initial {S : Finset ℕ} (odd : Odd D) (big : 1<D)
    (dp : 0<d) (cop : D.Coprime ξ.natAbs) (inv : (D:ℤ)*d ≡ ξ [ZMOD 2^J])
    (sz : ξ.natAbs<2^a) (bd : D≤2^m)
    (words : ∀ i : ℕ, (d-1)/2^i%2^m∈S)
    (room : a+S.card+m≤J) : ∃ l : ℕ, 0<l ∧ D∣2^l-1 ∧ l≤D ∧ l≤S.card := by
  have lp := Nat.totient_pos.mpr odd.pos
  have step := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)
  have ex : ∃ l : ℕ, 0<l ∧ D∣2^l-1 :=
    ⟨_,lp,(Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp step.symm⟩
  have least : Nat.find ex≤D :=
    (Nat.find_min' ex ⟨lp,(Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp step.symm⟩).trans
      (Nat.totient_le D)
  refine ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,least,?_⟩
  apply primrose_count odd big dp cop inv sz (one_dvd D) (one_dvd (2^1-1))
    (by rwa [one_mul]) _ words (by rwa [one_mul])
  intro h hp ht dv
  rw [one_mul] at dv
  exact (Nat.find_min ex ht) ⟨hp,dv⟩

#print axioms primrose_count
#print axioms primrose_initial

end FiveSeedForest
