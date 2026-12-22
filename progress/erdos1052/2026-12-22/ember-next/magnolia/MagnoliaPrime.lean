import MagnoliaResidue
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.ArithmeticFunction.Misc

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open Polynomial

open Nat in
theorem magnolia_prime (hn : 1<n) (hd : n∣15^h) :
    ∃p∈(2^(15^h)-1:ℕ).primeFactors,orderOf (2:ZMod p)=n := by
  let b : ℕ := 2
  have hgt : 1 < (eval (↑b) (cyclotomic n ℤ)).natAbs :=
    sub_one_lt_natAbs_cyclotomic_eval (q:=2) hn (by decide)
  let p := minFac (eval (↑b) (cyclotomic n ℤ)).natAbs
  have hprime : Fact p.Prime := ⟨minFac_prime hgt.ne'⟩
  have hroot : IsRoot (cyclotomic n (ZMod p)) (castRingHom (ZMod p) b) := by
    have : ((b : ℤ) : ZMod p) = ↑(Int.castRingHom (ZMod p) b) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int n (ZMod p), eval_map, coe_castRingHom,
      ← Int.cast_natCast, this, eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.1
    exact mod_cast minFac_dvd (eval (↑b) (cyclotomic n ℤ)).natAbs
  have root : IsRoot (cyclotomic n (ZMod p)) 2 := by simpa [b] using hroot
  have pow : (2:ZMod p)^n=1 := by
    have r := root.dvd (cyclotomic.dvd_X_pow_sub_one n (ZMod p))
    simpa [Polynomial.IsRoot.def, sub_eq_zero] using r
  have dm := (orderOf_dvd_of_pow_eq_one pow).trans hd
  have hnot : ¬p∣n := by
    intro d
    have p15 := hprime.1.dvd_of_dvd_pow (d.trans hd)
    have hz := (ZMod.natCast_eq_zero_iff 15 p).mpr p15
    norm_num at hz
    have h4 : (2:ZMod p)^4=1 := by linear_combination hz
    have o := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 15 4).pow_left h)
      dm (orderOf_dvd_of_pow_eq_one h4)
    have bad := orderOf_eq_one_iff.mp o
    exact one_ne_zero (by linear_combination bad : (1:ZMod p)=0)
  let : NeZero (n : ZMod p) := NeZero.of_not_dvd (ZMod p) hnot
  have order := (isRoot_cyclotomic_iff.mp root).eq_orderOf
  have big : 1<(2:ℕ)^(15^h) := one_lt_pow₀ (by decide) (by positivity)
  refine ⟨p,Nat.mem_primeFactors.mpr ⟨hprime.1,?_,by omega⟩,order.symm⟩
  rw [←ZMod.natCast_eq_zero_iff, Nat.cast_sub big.le,Nat.cast_pow,Nat.cast_two,
    Nat.cast_one,sub_eq_zero]
  exact orderOf_dvd_iff_pow_eq_one.mp dm

theorem magnolia_primes (h : ℕ) :
    h^2≤(2^(15^h)-1:ℕ).primeFactors.card := by
  have card : (Nat.divisors (15^h)).card=(h+1)*(h+1) := by
    rw [show (15:ℕ)=3*5 by decide,mul_pow,
      ((by decide : Nat.Coprime 3 5).pow h h).card_divisors_mul,
      Nat.divisors_prime_pow (by decide : Nat.Prime 3),
      Nat.divisors_prime_pow (by decide : Nat.Prime 5),card_map,card_map,card_range]
  have sub : (Nat.divisors (15^h)).erase 1 ⊆
      (2^(15^h)-1:ℕ).primeFactors.image (fun p => orderOf (2:ZMod p)) := by
    intro n hn
    obtain ⟨ne,dv⟩ := mem_erase.mp hn
    have := Nat.pos_of_mem_divisors dv
    exact mem_image.mpr (magnolia_prime (by omega) (Nat.mem_divisors.mp dv).1)
  have hit := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (Nat.one_mem_divisors.mpr (by positivity)),card] at hit
  have : h^2+1≤(h+1)*(h+1) := by nlinarith
  omega

#print axioms magnolia_prime
#print axioms magnolia_primes

end FiveSeedForest
