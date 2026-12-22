import SalviaBins

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem salvia_exchange (aff : ∀ i ≤67092480, f i+i*X ≡ f 0 [MOD D])
    (ij : i+j=k) (bound : k≤67092480) : f k+j*X ≡ f i [MOD D] := by
  apply Nat.ModEq.add_right_cancel' (i*X)
  rw [add_assoc,←add_mul,add_comm j,ij]
  exact (aff k bound).trans (aff i (by omega)).symm

theorem salvia_move (aff : ∀ i ≤67092480, f i+i*X ≡ f 0 [MOD D]) (small : h≤8192)
    (orientation : h*X ≡ y [MOD D] ∨ h*X+y ≡ 0 [MOD D]) (limit : k<4096) :
    (∃ i ≤67092480, f i ≡ f 33546240+k*y [MOD D]) ∧ (∃ i ≤67092480, f i+k*y ≡ f 33546240 [MOD D]) := by
  have le := Nat.mul_le_mul (show k≤4095 by omega) small
  have up := salvia_exchange aff (show 33546240+k*h=33546240+k*h from rfl) (by omega)
  have lo := salvia_exchange aff (show 33546240-k*h+k*h=33546240 by omega) (by decide)
  rcases orientation with pos|neg
  · have hit := pos.mul_left k
    rw [←mul_assoc] at hit
    exact ⟨⟨33546240-k*h,by omega,lo.symm.trans (hit.add_left _)⟩,
      ⟨33546240+k*h,by omega,(hit.symm.add_left _).trans up⟩⟩
  have hit := neg.mul_left k
  rw [mul_add,←mul_assoc,mul_zero] at hit
  refine ⟨⟨33546240+k*h,by omega,?_⟩,⟨33546240-k*h,by omega,?_⟩⟩
  · apply Nat.ModEq.trans _ (up.add_right (k*y))
    rw [add_assoc]
    simpa only [add_zero] using (hit.symm.add_left (f (33546240+k*h)))
  apply (lo.symm.add_right (k*y)).trans
  rw [add_assoc]
  simpa only [add_zero] using (hit.add_left (f 33546240))

#print axioms salvia_exchange
#print axioms salvia_move

end FiveSeedForest
