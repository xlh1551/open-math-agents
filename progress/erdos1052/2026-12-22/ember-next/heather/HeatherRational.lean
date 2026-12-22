import HeatherGain

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem heather_rational (bad : PoppyBad e d)
    (half : (2:ℤ)^(e/2) ≡ r [ZMOD e]) (sm : |r|≤180)
    (odd : A%2=1) (res : A*e ≡ c [MOD 2^w])
    (wide : Nat.log 2 e≤2*w) (short : w≤(e-2*bayWidth d+3)/2)
    (low : c≤2^L) (high : 4*((3+2*r.natAbs^2)*A)≤2^(e-2*bayWidth d-Nat.log 2 e)*c) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(e-2*bayWidth d+L)+455 := by
  obtain ⟨v,m,q,k,H⟩ := heather_record bad half sm
  apply heather_gain H (quinoa_path bad) odd res wide short low
  have step := high.trans (Nat.mul_le_mul_right c H.lowerK.le)
  rw [mul_assoc 4 k c,mul_comm k c] at step
  omega

theorem heather_half (bad : PoppyBad e d)
    (half : (2:ℤ)^(e/2) ≡ r [ZMOD e]) (sm : |r|≤180)
    (odd : A%2=1) (res : A*e ≡ c [MOD 2^((Nat.log 2 e+1)/2)])
    (low : c≤2^L) (high : 4*((3+2*r.natAbs^2)*A)≤2^(e-2*bayWidth d-Nat.log 2 e)*c) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(e-2*bayWidth d+L)+455 := by
  have dist := (freesia_failure bad half sm).1
  exact heather_rational bad half sm odd res (by omega) (by omega) low high

#print axioms heather_rational
#print axioms heather_half

end FiveSeedForest
