import PeonyPowers

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem peony_third (H : PeonyLower e d a h u q) (far : 3*a≤e) :
    13*h<3*e+40 := by
  by_cases high : 4≤h
  · have x := peony_exponents H high (show 0<3 by decide)
      (by have := H.ha;omega)
    by_cases gt : 3*a<e
    · have y := peony_exponents H high (show 0<4 by decide) (by omega)
      have := H.ha
      omega
    omega
  omega

theorem peony_cubic (H : PeonyLower e d a h u q) (high : 4≤h)
    (mid : 2*a<e) (le : e≤3*a) :
    ∃R : ℕ,0<R ∧ (2^a-d)^3+2^(3*a-e)=d*R ∧ R*2^(3*h)<2^(2*a+8) := by
  obtain ⟨R,eq⟩ := peony_divides H (le_refl e) le
  have rp : 0<R := by
    by_contra! no
    rw [show R=0 by omega,mul_zero] at eq
    have : 0<2^(3*a-e) := by positivity
    omega
  have bd := peony_scale H high rp (show 0<3 by decide) (by omega : 3*a-e<a) eq
  rw [Nat.sub_self,pow_zero,one_mul] at eq
  refine ⟨R,rp,eq,?_⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^a))
  rw [←mul_assoc,mul_comm (2^a) R,mul_comm 3 h,←pow_add]
  rwa [show a+(2*a+8)=2+(e-e)+a*3+2*3 by omega]

#print axioms peony_third
#print axioms peony_cubic

end FiveSeedForest
