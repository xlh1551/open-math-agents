import JacarandaFraction

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem jacaranda_signed (H : HeatherRecord e d j h u v m q k r)
    (path : QuillPath d) (odd : A%2=1) (res : A*e ≡ c [MOD 2^w])
    (wide : Nat.log 2 e≤2*w) (short : w≤(u+3)/2)
    (low : c≤2^L) (high : (3+2*r.natAbs^2)*A≤c*k) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(u+L)+437 := by
  have wu : w≤u := by have := H.time;have := H.far;omega
  have md := heather_precision H short
  have log : 0<Nat.log 2 e := Nat.le_log_of_pow_le (by decide) (by have := H.large;omega)
  have aux : (1+2*r.natAbs^2+2)*A≤c*k := by rwa [show 1+2*r.natAbs^2+2=3+2*r.natAbs^2 by omega]
  exact jacaranda_apply path H.legal H.ds odd log H.gap wide
    (gorse_size H.lower wu md res aux (by omega) (by omega) low H.upperK.le)

theorem jacaranda_general (bad : PoppyBad e d)
    (half : (2:ℤ)^(e/2) ≡ r [ZMOD e]) (sm : |r|≤180)
    (odd : A%2=1) (res : A*e ≡ c [MOD 2^w])
    (wide : Nat.log 2 e≤2*w) (short : w≤(e-2*bayWidth d+3)/2)
    (low : c≤2^L) (high : 4*((3+2*r.natAbs^2)*A)≤2^(e-2*bayWidth d-Nat.log 2 e)*c) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(e-2*bayWidth d+L)+437 := by
  obtain ⟨v,m,q,k,H⟩ := heather_record bad half sm
  apply jacaranda_signed H (quinoa_path bad) odd res wide short low
  have step := high.trans (Nat.mul_le_mul_right c H.lowerK.le)
  rw [mul_assoc 4 k c,mul_comm k c] at step
  omega

theorem jacaranda_half (bad : PoppyBad e d)
    (half : (2:ℤ)^(e/2) ≡ r [ZMOD e]) (sm : |r|≤180)
    (odd : A%2=1) (res : A*e ≡ c [MOD 2^((Nat.log 2 e+1)/2)])
    (low : c≤2^L) (high : 4*((3+2*r.natAbs^2)*A)≤2^(e-2*bayWidth d-Nat.log 2 e)*c) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(e-2*bayWidth d+L)+437 := by
  have dist := (freesia_failure bad half sm).1
  exact jacaranda_general bad half sm odd res (by omega) (by omega) low high

#print axioms jacaranda_signed
#print axioms jacaranda_general
#print axioms jacaranda_half

end FiveSeedForest
