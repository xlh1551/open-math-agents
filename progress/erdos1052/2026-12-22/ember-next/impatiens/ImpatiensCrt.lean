import ImpatiensCycle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem imp_coprime (pp : p.Prime) (big : 15<p) (pos : 0<c) (small : c≤15) :
    Nat.Coprime c p := by
  apply (pp.coprime_iff_not_dvd.mpr _).symm
  intro dv
  have := Nat.le_of_dvd pos dv
  omega

theorem imp_plus (cp : Nat.Coprime c p) (sh : e/2=b+k)
    (hp : 2^b ≡ 1 [MOD p]) (hc : 2^b ≡ 1 [MOD c]) :
    (2:ℤ)^(e/2) ≡ 2^k [ZMOD ↑(c*p)] := by
  have md := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨hc,hp⟩
  have hit := Int.natCast_modEq_iff.mpr (md.mul_right (2^k))
  rw [←pow_add,←sh,one_mul] at hit
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hit

theorem imp_minus (cp : Nat.Coprime c p) (sh : e/2=b+k)
    (hp : 2^b+1 ≡ 0 [MOD p]) (hc : 2^b+1 ≡ 0 [MOD c]) :
    (2:ℤ)^(e/2) ≡ -(2^k) [ZMOD ↑(c*p)] := by
  have md := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨hc,hp⟩
  have hit := Int.natCast_modEq_iff.mpr (md.mul_right (2^k))
  rw [add_mul,←pow_add,←sh,one_mul,zero_mul] at hit
  apply Int.ModEq.add_right_cancel' ((2:ℤ)^k)
  rw [neg_add_cancel]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_zero] using hit

#print axioms imp_coprime
#print axioms imp_plus
#print axioms imp_minus

end FiveSeedForest
