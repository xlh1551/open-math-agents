import NettleInterval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nettle_unique (big : q≤d) (odd : d%2=1) (oq : q%2=1) (ox : x%2=1)
    (main : d^2+b ≡ d*q [MOD 2^w]) (other : x^2+b ≡ x*q [MOD 2^w]) :
    d ≡ x [MOD 2^w] := by
  let t := d+x-q
  have link : t+q=d+x := Nat.sub_add_cancel (by omega)
  have cop : Nat.Coprime (2^w) t :=
    (Nat.coprime_two_right.mpr (show Odd t from Nat.odd_iff.mpr (by omega))).symm.pow_left w
  apply Nat.ModEq.cancel_right_of_coprime cop
  apply Nat.ModEq.add_right_cancel' (d*q+x*q+b)
  have l : d*t+(d*q+x*q+b)=d^2+b+(x*q+d*x) := by nlinarith only [congrArg (d*·) link]
  have r : x*t+(d*q+x*q+b)=d*q+(x^2+b+d*x) := by nlinarith only [congrArg (x*·) link]
  rw [l,r]
  exact main.add (other.symm.add_right _)

theorem nettle_quadratic (first : elmDistance d (2^c)^2+2^u=d*q) (hc : h≤c) :
    d^2+2^u ≡ d*q [MOD 2^h] := by
  have rel : d^2+2^u+(2^c)^2=d*q+2*d*2^c := by nlinarith only [first,yew_square d (2^c)]
  have zc : 2^c ≡ 0 [MOD 2^h] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hc)
  have l := (Nat.ModEq.refl (a:=d^2+2^u)).add (zc.pow 2)
  have r := (Nat.ModEq.refl (a:=d*q)).add (zc.mul_left (2*d))
  rw [rel] at l
  simpa using l.symm.trans r

theorem nettle_nonzero {Z : ℤ} (hit : Int.ModEq ((2^h:ℕ):ℤ) (d:ℤ) Z)
    (eq : Z^2+((2^u:ℕ):ℤ)=Z*q) (deep : 1≤h)
    (odd : d%2=1) (oq : q%2=1) (big : q≤d) (lt : d<2^c)
    (main : d^2+2^u ≡ d*q [MOD 2^c]) : False := by
  have pos : 0<((2^u:ℕ):ℤ) := by positivity
  have qp : 0≤(q:ℤ) := by positivity
  have mult : 0<Z*((q:ℤ)-Z) := by nlinarith
  obtain ⟨lz,rz⟩ := (mul_pos_iff.mp mult).resolve_right (by rintro ⟨a,b⟩;omega)
  let x := Z.toNat
  have zx : (x:ℤ)=Z := Int.toNat_of_nonneg lz.le
  have xl : x<q := by omega
  rw [←zx] at hit eq
  have link := Int.natCast_modEq_iff.mp hit
  have ox : x%2=1 := by
    have hh : d ≡ x [MOD 2] := link.of_dvd (pow_dvd_pow 2 deep)
    exact (Eq.symm hh).trans odd
  have ex : x^2+2^u=x*q := by exact_mod_cast eq
  have same := nettle_unique big odd oq ox main (by rw [ex])
  have := same.eq_of_lt_of_lt lt (by omega)
  omega

#print axioms nettle_unique
#print axioms nettle_quadratic
#print axioms nettle_nonzero

end FiveSeedForest
