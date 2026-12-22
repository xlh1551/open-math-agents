import UrsiniaRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ursinia_size {Z : ℕ} (qlo : X<4*q) (qhi : q<X) (alo : 121*Z<128*A)
    (ahi : A≤Z) (pay : L+2*A=A^2*q) (room : 1024≤X*Z) :
    X*Z^2≤8*L ∧ L<X*Z^2 ∧ (2*L<X*Z^2 → 16*q<9*X) := by
  have margin := Nat.mul_le_mul_right Z room
  have base := Nat.pow_le_pow_left alo.le 2
  have low := Nat.mul_le_mul base qlo.le
  have up := Nat.mul_le_mul (Nat.pow_le_pow_left ahi 2) qhi.le
  have ap : 0<A := by omega
  have lo : X*Z^2≤8*L := by
    ring_nf at margin low pay ⊢
    omega
  have hi : L<X*Z^2 := by
    ring_nf at up pay ⊢
    omega
  refine ⟨lo,hi,?_⟩
  intro small
  by_contra! big
  have gain := Nat.mul_le_mul base big
  ring_nf at gain small margin pay
  omega

#print axioms ursinia_size

end FiveSeedForest
