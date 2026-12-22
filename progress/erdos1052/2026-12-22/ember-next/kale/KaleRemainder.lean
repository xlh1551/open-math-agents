import KaleLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {M A Z T P X B : ℤ}

theorem kale_remainder (sq : Z^2=8*A) (ma : M∣A) (mt : M∣T) :
    let K := 11*A-2*T
    let J := 9*A-T+Z*K
    let W := 1+Z+J
    M*M∣(1-Z+T)*W-1-A*W^2 := by
  intro K J W
  have mk : M∣K := dvd_sub (dvd_mul_of_dvd_right ma _) (dvd_mul_of_dvd_right mt _)
  have mj : M∣J := dvd_add (dvd_sub (dvd_mul_of_dvd_right ma _) mt) (dvd_mul_of_dvd_right mk _)
  have mz : M∣Z^2 := sq.symm ▸ dvd_mul_of_dvd_right ma 8
  have eq : (1-Z+T)*W-1-A*W^2 =
      T*J-Z^2*K-A*(Z^2+2*J+2*Z*J+J*J) := by
    unfold W J K
    linear_combination -sq
  rw [eq]
  exact dvd_sub (dvd_sub (mul_dvd_mul mt mj) (mul_dvd_mul mz mk))
    (mul_dvd_mul ma (dvd_add (dvd_add (dvd_add mz (dvd_mul_of_dvd_right mj _))
      (dvd_mul_of_dvd_right mj _)) (dvd_mul_of_dvd_right mj _)))

theorem kale_candidate (sq : X^2=8*B) (mb : M∣B) (mt : M∣T) (P : ℤ) :
    M*M∣kaleResidual P (1-P*X+T) B (kaleS3 P X B T) := by
  have h := kale_remainder (Z:=P*X) (A:=P^2*B)
    (by rw [mul_pow,sq];ring) (dvd_mul_of_dvd_right mb _) mt
  convert dvd_mul_of_dvd_left h P using 1 <;> try rfl
  unfold kaleResidual kaleS3 kaleS2 kaleS1
  ring

#print axioms kale_remainder
#print axioms kale_candidate

end FiveSeedForest
