import KaleErrors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P X T M B Y Z R S : ℤ}

def kaleResidual (P R B Y : ℤ) := R*Y-P-P*B*Y^2

theorem kale_lift (hit : (2:ℤ)^t ∣ kaleResidual P R B Y)
    (test : (2:ℤ)^t ∣ kaleResidual P R B S) (odd : 2∣R-1) (even : 2∣B) :
    Y ≡ S [ZMOD 2^t] := by
  have cop : IsCoprime (2:ℤ) (R-P*B*(Y+S)) := by
    obtain ⟨a,ha⟩ := odd
    obtain ⟨b,hb⟩ := even
    exact ⟨P*b*(Y+S)-a,1,by rw [hb];linear_combination ha⟩
  apply Int.modEq_iff_dvd.mpr
  apply cop.pow_left.dvd_of_dvd_mul_right
  rw [show (S-Y)*(R-P*B*(Y+S))=kaleResidual P R B S-kaleResidual P R B Y by
    unfold kaleResidual;ring]
  exact dvd_sub test hit

theorem kale_actual (md : (1:ℤ)+B*Y^2 ≡ Y*Z [ZMOD M]) (eq : R=P*Z) :
    M∣kaleResidual P R B Y := by
  rw [eq,show kaleResidual P (P*Z) B Y=P*(Y*Z-(1+B*Y^2)) by unfold kaleResidual;ring]
  exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp md) _

theorem kale_odd (xe : 2∣X) (te : 2∣T) (P : ℤ) : 2∣1-P*X+T-1 := by
  rw [show 1-P*X+T-1=T-P*X by ring]
  exact dvd_sub te (dvd_mul_of_dvd_right xe _)

#print axioms kale_lift
#print axioms kale_actual
#print axioms kale_odd

end FiveSeedForest
