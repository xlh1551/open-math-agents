import VervainPairs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vervain_log_factor (bad : VervainBad e d) (hp : p.Prime) (dv : p∣e)
    (big : 256≤a) (le : p≤a) : e<128*a^4*Nat.log 2 e := by
  obtain ⟨odd,dvd,F,m,rfl,mm,least,prime,fail⟩ := bad
  have low : 3≤p := by have := hp.two_le;have := Nat.odd_iff.mp (odd.of_dvd_nat dv);omega
  have ht := fern_forest F mm least odd dvd
  have h := tansy_bound F mm least prime odd dvd low dv
  have upper := h.trans_le (Nat.mul_le_mul (tansy_coefficient big le)
    (show e+4-4*F.cost m≤Nat.log 2 e by omega))
  rw [show (256:ℕ)=2*128 by decide,mul_assoc 2,mul_assoc 2] at upper
  omega

theorem vervain_log_cut (big : 8≤b) (log : t=Nat.log 2 N) :
    vervainExponents N ⊆ Icc 1 (128*(2^b)^4*t) ∪ umberCover N b := by
  intro e mem
  obtain ⟨le,gt,d,h⟩ := vervain_member mem
  apply mem_union.mpr
  rcases le_or_gt e.minFac (2^b) with lo|hi
  · have hp := Nat.minFac_prime (show e≠1 by omega)
    have power : 256≤2^b := Nat.pow_le_pow_right (by decide : 0<2) big
    have step : Nat.log 2 e≤t := log.symm ▸ Nat.log_mono_right le
    have lim := vervain_log_factor h hp (Nat.minFac_dvd e) power lo
    exact Or.inl (mem_Icc.mpr ⟨gt.le,lim.le.trans (Nat.mul_le_mul_left _ step)⟩)
  exact Or.inr (umber_cover ⟨by omega,fun _ hp dv =>
    hi.trans_le (Nat.minFac_le_of_dvd hp.two_le dv)⟩ gt le)

#print axioms vervain_log_factor
#print axioms vervain_log_cut

end FiveSeedForest
