import FuchsiaRecord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ : ℤ}

def GalVal (k : ℕ) (α : ℤ) : Prop := α ≡ 2^k [ZMOD 2^(k+1)]

theorem gal_nat (x k : ℕ) : GalVal k x ↔ x ≡ 2^k [MOD 2^(k+1)] := by
  rw [←Int.natCast_modEq_iff]
  push_cast
  rfl

theorem gal_unit (x : ℕ) (odd : x%2=1) : GalVal 0 x := (gal_nat x 0).mpr odd

theorem gal_pow (k : ℕ) : GalVal k (2^k) := Int.ModEq.refl _

theorem gal_zero (h : GalVal k α) (small : l≤k) : α ≡ 0 [ZMOD 2^l] := by
  unfold GalVal at h
  exact (h.of_dvd (pow_dvd_pow (2:ℤ) (show l≤k+1 by omega))).trans
    (pow_dvd_pow (2:ℤ) small).modEq_zero_int

theorem gal_down (h : GalVal k α) (eq : β ≡ α [ZMOD 2^l]) (lt : k<l) : GalVal k β :=
  (eq.of_dvd (pow_dvd_pow (2:ℤ) lt)).trans h

theorem gal_not_zero (h : GalVal k α) (eq : α ≡ 0 [ZMOD 2^(k+1)]) : False := by
  unfold GalVal at h
  have dv := Int.modEq_zero_iff_dvd.mp (h.symm.trans eq)
  rw [pow_succ] at dv
  have small : (2:ℤ)∣1 := Int.dvd_of_mul_dvd_mul_left (by positivity : (2:ℤ)^k≠0)
    (by rwa [mul_one])
  norm_num at small

theorem gal_unique (h : GalVal k α) (g : GalVal l α) : k=l := by
  rcases lt_trichotomy k l with lt|eq|lt
  · exact False.elim (gal_not_zero h (gal_zero g lt))
  · exact eq
  exact False.elim (gal_not_zero g (gal_zero h lt))

#print axioms gal_nat
#print axioms gal_unit
#print axioms gal_pow
#print axioms gal_zero
#print axioms gal_down
#print axioms gal_not_zero
#print axioms gal_unique

end FiveSeedForest
