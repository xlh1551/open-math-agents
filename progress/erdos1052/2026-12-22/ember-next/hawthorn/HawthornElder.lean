import HawthornUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem haw_elder (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q) :
    ElderData e d (bayWidth d) (2*bayWidth d-e) t q := by
  obtain ⟨p,A⟩ := elder_data bad upper
  have sm := (eust_residue bad upper H (R:=(2:ℤ)^(e/2)) (Int.ModEq.refl _)).2.1
  have big := (quill_facts bad).2.2.1
  have grow := (nerine_growth (by omega : 361≤e)).2
  have sp := H.high.split
  have lt := H.high.lt
  have w : e<2^bayWidth d := (Nat.lt_pow_succ_log_self (by decide : 1<2) e).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have main := H.high.main
  rw [←H.hu] at main
  have odd : Odd d := Nat.odd_iff.mpr (by have := A.odd;omega)
  have same : p ≡ q [MOD 2^bayWidth d] :=
    Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right _).symm
      (A.main.symm.trans main)
  have eq := same.eq_of_lt_of_lt (A.small.trans w) (sm.trans w)
  have time := H.time
  rw [←eq,show t=(2*bayWidth d-e+1)/2 by omega]
  exact A

theorem haw_elder_small (H : ElderData e d j u t q) (sm : R.natAbs≤180) :
    (q:ℤ)≠2^u+(1-2^t*R)^2 := by
  intro eq
  have bd := elder_range H eq
  have le : |R|≤180 := by rw [←Int.natCast_natAbs];omega
  have lm := abs_le.mp le
  have cut : (2:ℤ)^t<2^17 := by norm_num;nlinarith
  have := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp cut
  exact elder_finite H eq le (by omega)

theorem haw_upper_power (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (dyad : R.natAbs=2^k) :
    (q:ℤ)≠2^(2*bayWidth d-e)+(1-2^t*R)^2 := by
  rcases le_or_gt 8 k with lg|sm
  · exact haw_upper bad upper H lg (by omega) (by omega)
  have := Nat.pow_le_pow_right (by decide : 0<2) (show k≤7 by omega)
  exact haw_elder_small (haw_elder bad upper H) (by omega)

#print axioms haw_elder
#print axioms haw_elder_small
#print axioms haw_upper_power

end FiveSeedForest
