import QueenflowerWindows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem queenflower_unit (D : Sweetpea e d j h u g m q) (split : u=2*w+t)
    (op : Odd P) (ps : P.natAbs≤2^L) (md : P*q ≡ 1 [ZMOD 2^w]) :
    w≤4*L+2*(g+t+1) := by
  have ou := Nat.odd_iff.mp D.odd
  have inv := iris_inverse D.lower
  have le : w≤u := by omega
  have odd := Int.odd_iff.mp op
  by_cases pos : 0<P
  · have hit : P.natAbs*q ≡ 1 [MOD 2^w] := by
      apply Int.natCast_modEq_iff.mp
      push_cast
      rw [abs_of_pos pos]
      exact md
    have := mim_positive D (by omega) ps (mim_inverse inv le hit) le
    omega
  have hit : 2^w∣P.natAbs*q+1 := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    rw [abs_of_nonpos (le_of_not_gt pos),neg_mul,add_comm,←sub_eq_add_neg]
    exact Int.modEq_iff_dvd.mp md
  have := pet_bound D ((nast_neg inv le).mpr hit) ps (by omega)
  have := D.scale
  omega

theorem queenflower_short (words : ∀ m i : ℕ, (d-1)/2^i%2^m∈S m)
    (low : w≤4*L+2*(g+t+1)) : Quercus S (L+5) (w/(g+t+1)) := by
  have cap : w/(g+t+1)<4*L+3 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<g+t+1)).mpr
    nlinarith
  exact quercus_short words (by omega) rfl (by omega)

#print axioms queenflower_unit
#print axioms queenflower_short

end FiveSeedForest
