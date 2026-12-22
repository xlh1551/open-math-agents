import KerriaUniform

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem kerria_family {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (form : padicValNat 2 n=16*kerriaQ y*k+1) (cap : k≤32768*4^y) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  exact (kerria_uniform D free form (by decide) (dvd_refl _) (kerria_bound y) cap).resolve_right
    (by rintro ⟨_,h,_⟩;omega)

theorem kerria_full {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (form : padicValNat 2 n=16*primorial y*k+1) (cap : k≤32768*4^y) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  exact (kerria_uniform D free form (by decide) (kerria_product y)
    (primorial_le_four_pow y) cap).resolve_right (by rintro ⟨_,h,_⟩;omega)

theorem kerria_cofactor (pp : p.Prime) (small : p≤y) (div : 16*primorial y∣e-1)
    (pos : 0<e) : ¬p∣e := by
  have dv := (dvd_mul_of_dvd_right (pp.dvd_primorial_iff.mpr small) 16).trans div
  intro hit
  have one : p∣1 := by
    have both := Nat.dvd_sub hit dv
    rwa [show e-(e-1)=1 by omega] at both
  exact pp.ne_one (Nat.dvd_one.mp one)

theorem kerria_residue (large : 3<p) (pp : p.Prime) (dvd : p∣x^2+x+1) :
    p%6=1 := by
  let : Fact p.Prime := ⟨pp⟩
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at zero
  have ne : (x:ZMod p)≠0 := by
    intro v
    rw [v] at zero
    simp at zero
  have cb : (x:ZMod p)^3=1 := by
    linear_combination ((x:ZMod p)-1)*zero
  have three := (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _
    (orderOf_dvd_of_pow_eq_one cb)
  rcases three with one|ord
  · have hx := orderOf_eq_one_iff.mp one
    rw [hx] at zero
    have bad : (↑(3:ℕ):ZMod p)=0 := by push_cast;linear_combination zero
    have := Nat.le_of_dvd (by decide : 0<3) ((ZMod.natCast_eq_zero_iff _ _).mp bad)
    omega
  have fer : (x:ZMod p)^(p-1)=1 := ZMod.pow_card_sub_one_eq_one ne
  have dv := orderOf_dvd_of_pow_eq_one fer
  rw [ord] at dv
  have parity := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  omega

#print axioms kerria_family
#print axioms kerria_full
#print axioms kerria_cofactor
#print axioms kerria_residue

end FiveSeedForest
