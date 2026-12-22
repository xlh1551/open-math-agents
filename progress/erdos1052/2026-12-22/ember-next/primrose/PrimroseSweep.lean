import PrimrosePartial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {ξ δ : ℤ} {J : ℕ}

theorem primrose_cover {f : ℕ → ℕ} (gp : 0<G)
    (bd : ∀ i<T, f i<G*T) (same : ∀ i<T, ∀ j<T, f i ≡ f j [MOD G])
    (diff : ∀ i j : ℕ, i<j → j<T → f i≠f j) :
    ∀ b<T, ∃ i<T, f i=f 0%G+G*b := by
  let g := fun i => f i/G
  have sub : (range T).image g ⊆ range T := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul gp).mpr
      (by rw [mul_comm];exact bd i (mem_range.mp hi)))
  have inj : Set.InjOn g (range T : Finset ℕ) := by
    intro i hi j hj eq
    have it := mem_range.mp hi
    have jt := mem_range.mp hj
    have h : f i=f j := Nat.ext_div_modEq (show f i/G=f j/G from eq) (same i it j jt)
    exact le_antisymm (not_lt.mp (fun lt => diff j i lt it h.symm))
      (not_lt.mp (fun lt => diff i j lt jt h))
  have full := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj])
  intro b bt
  have bm : b∈(range T).image g := by rw [full];exact mem_range.mpr bt
  obtain ⟨i,hi,eq⟩ := mem_image.mp bm
  have it := mem_range.mp hi
  have rem : f i%G=f 0%G := same i it 0 (by omega)
  exact ⟨i,it,by rw [←eq,←rem];exact (Nat.mod_add_div (f i) G).symm⟩

theorem primrose_eight {f : ℕ → ℕ} (og : Odd G) (large : 8≤T)
    (cover : ∀ b<T, ∃ i<T, f i=f 0%G+G*b) (D : ℕ) :
    ∃ i<T, D*2+f i ≡ 0 [MOD 8] := by
  let y := D*2+f 0%G
  have co : G.Coprime 8 := (Nat.coprime_two_right.mpr og).pow_right 3
  obtain ⟨b,lt,eq⟩ := Nat.exists_mul_mod_eq_of_coprime (8-y%8) co (by decide)
  obtain ⟨i,it,link⟩ := cover b (by omega)
  refine ⟨i,it,?_⟩
  rw [link,←add_assoc]
  apply ((Nat.mod_modEq y 8).symm.add (show G*b ≡ 8-y%8 [MOD 8] from eq)).trans
  rw [Nat.add_sub_of_le (by omega : y%8≤8)]
  decide

theorem primrose_forbidden (legal : Ivy (d-1)) (odd : Odd D) (state : Primrose D d J ξ i z)
    (room : i+3≤J) (hit : D*2+z ≡ 0 [MOD 8]) : False := by
  have step := state.bits.of_dvd (pow_dvd_pow 2 (by omega : 3≤J-i))
  have same : D*((d-1)/2^i) ≡ D*2 [MOD 8] :=
    Nat.ModEq.add_right_cancel' z (step.trans hit.symm)
  have eq : (d-1)/2^i ≡ 2 [MOD 8] :=
    Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right 3).symm same
  exact iris_forbidden legal i eq

#print axioms primrose_cover
#print axioms primrose_eight
#print axioms primrose_forbidden

end FiveSeedForest
