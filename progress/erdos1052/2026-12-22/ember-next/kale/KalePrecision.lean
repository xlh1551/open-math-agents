import KaleRemainder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P X T B Y : ℤ}

theorem kale_precise (mw : w≤m) (wj : m+m≤j) (we : 1≤w)
    (xw : (2:ℤ)^w∣X) (mb : (2:ℤ)^m∣B) (mt : (2:ℤ)^m∣T)
    (sq : X^2=8*B)
    (actual : (2:ℤ)^j∣kaleResidual P (1-P*X+T) B Y) :
    Y ≡ kaleS1 P X [ZMOD 2^m] ∧
    Y ≡ kaleS2 P X B T [ZMOD 2^(m+w)] ∧
    Y ≡ kaleS3 P X B T [ZMOD 2^(m+m)] := by
  have ev : (2:ℤ)∣2^w := dvd_pow_self _ (by omega : w≠0)
  have em : (2:ℤ)∣2^m := ev.trans (pow_dvd_pow 2 mw)
  have r := kale_candidate sq mb mt P
  rw [←pow_add] at r
  have c := kale_lift ((pow_dvd_pow (2:ℤ) wj).trans actual) r
    (kale_odd (ev.trans xw) (em.trans mt) P) (em.trans mb)
  have twice : Y ≡ kaleS2 P X B T [ZMOD 2^(m+w)] := by
    apply (c.of_dvd (pow_dvd_pow _ (by omega : m+w≤m+m))).trans
    unfold kaleS3
    rw [Int.add_modEq_left_iff,pow_add,mul_comm ((2:ℤ)^m)]
    exact mul_dvd_mul (dvd_mul_of_dvd_right xw _)
      (dvd_sub (dvd_mul_of_dvd_right mb _) (dvd_mul_of_dvd_right mt _))
  refine ⟨(twice.of_dvd (pow_dvd_pow _ (by omega : m≤m+w))).trans ?_,twice,c⟩
  unfold kaleS2
  exact Int.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right
    (dvd_sub (dvd_mul_of_dvd_right mb _) mt) _)

#print axioms kale_precise

end FiveSeedForest
