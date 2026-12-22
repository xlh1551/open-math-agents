import FactorGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- Global consequences with no restriction on the width. -/
theorem factor_five (bad : PoppyBad e d) (pow : e.minFac^5≤e) :
    e<2^75 ∧ e.minFac<392*Nat.log 2 e := by
  have big := (quill_facts bad).2.2.1
  have hp := Nat.minFac_prime (show e≠1 by omega)
  have lim := sedge_factor bad hp.one_lt (Nat.minFac_dvd e)
  have le : e.minFac<392*Nat.log 2 e := by
    refine Nat.lt_of_mul_lt_mul_right
      (show e.minFac*e.minFac^4<392*Nat.log 2 e*e.minFac^4 from ?_)
    rw [←pow_succ',mul_right_comm 392]
    exact pow.trans_lt lim
  have upper : e≤(392*Nat.log 2 e)^5 := by
    apply lim.le.trans
    rw [mul_right_comm 392,pow_succ' (392*Nat.log 2 e) 4]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le.le 4)
  refine ⟨?_,le⟩
  by_contra! high
  have grow := factor_growth_five ((Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : e≠0)).mpr high)
  exact grow.not_ge ((Nat.pow_log_le_self 2 (by omega)).trans upper)

theorem factor_six (bad : PoppyBad e d) : e<e.minFac^6 := by
  by_contra! le
  have big := (quill_facts bad).2.2.1
  have hp := Nat.minFac_prime (show e≠1 by omega)
  have lower := (factor_first bad hp (Nat.minFac_dvd e)).1
  have fst := factor_five bad ((Nat.pow_le_pow_right hp.pos (by decide : 5≤6)).trans le)
  have s75 : Nat.log 2 e<75 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((Nat.pow_log_le_self 2 (by omega)).trans_lt fst.1)
  have small : e.minFac^2<392*Nat.log 2 e := by
    refine Nat.lt_of_mul_lt_mul_right
      (show e.minFac^2*e.minFac^4<392*Nat.log 2 e*e.minFac^4 from ?_)
    rw [←pow_add,mul_right_comm 392]
    exact le.trans_lt (sedge_factor bad hp.one_lt (Nat.minFac_dvd e))
  have := Nat.pow_le_pow_left lower 2
  omega

#print axioms factor_five
#print axioms factor_six

end FiveSeedForest
