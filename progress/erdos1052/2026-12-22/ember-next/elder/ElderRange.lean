import ElderMinus

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem elder_range (H : ElderData e d j u t q) (eq : (q:ℤ)=2^u+(1-2^t*r)^2) :
    (2:ℤ)^t≤4*r^2 := by
  by_contra! small
  have nz := elder_nonzero H eq
  have pos : 0<r.natAbs := by omega
  obtain ⟨k,R,odd,id⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have hit : |r|=((2:ℤ)^k*R) := by
    rw [←Int.natCast_natAbs,id];push_cast;rfl
  have sm : 4*(2^k*R)^2<2^t := by
    rw [←sq_abs r,hit] at small
    exact_mod_cast small
  obtain ⟨x,y,b,S,C,P,pow⟩ := elder_shape H (Nat.odd_iff.mp odd) sm
  have value : (2:ℤ)^t*|r|=2*b*R := by rw [hit];exact_mod_cast pow
  rcases le_total 0 r with plus|minus
  · rw [abs_of_nonneg plus] at value
    rw [value] at eq
    apply elder_minus H P
    have line : (q:ℤ)+4*b*R=2^u+1+(2*(b:ℤ)*R)^2 := by rw [eq];ring
    exact_mod_cast line
  rw [abs_of_nonpos minus,mul_neg] at value
  rw [show 1-(2:ℤ)^t*r=1+2*b*R by omega] at eq
  exact elder_plus H P (by exact_mod_cast eq)

theorem elder_large (H : ElderData e d j u t q)
    (res : (2:ℤ)^(e/2) ≡ r [ZMOD e]) : 180 < |r| := by
  by_contra! sm
  have eq := elder_eq (H.residue r res) H.small (elder_small H sm)
  have bd := elder_range H eq
  have lm := abs_le.mp sm
  have cut : (2:ℤ)^t<2^17 := by norm_num;nlinarith
  have := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp cut
  exact elder_finite H eq sm (by omega)

#print axioms elder_range
#print axioms elder_large

end FiveSeedForest
