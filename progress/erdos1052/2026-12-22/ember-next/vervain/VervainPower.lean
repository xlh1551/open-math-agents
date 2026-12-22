import VervainCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vervain_power (kp : 2≤k) (step : e<A*G) (small : G^k≤e^(k-1)) :
    e<A^k := by
  have top := Nat.pow_lt_pow_left step (by omega : k≠0)
  rw [mul_pow] at top
  have low := top.trans_le (Nat.mul_le_mul_left _ small)
  have eq : e^k=e*e^(k-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)]
  rw [eq] at low
  exact Nat.lt_of_mul_lt_mul_right low

theorem vervain_outside (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (adm : VervainAdmissible F e e.minFac) (kp : 2≤k)
    (le : e≤N) (out : e∉vervainSet N k) :
    e^(k-1)<(e+4-4*F.cost m)^k := by
  have gt : 1<e := by
    have := fern_forest F mm least odd dvd
    have := (nettle_interval F mm least rfl rfl rfl).1
    omega
  have hp := Nat.minFac_prime (show e≠1 by omega)
  by_contra! small
  have step := vervain_factor F mm least odd dvd hp.one_lt (Nat.minFac_dvd e) adm
    (le_max_left 256 e.minFac) (le_max_right _ _)
  exact out (mem_filter.mpr ⟨mem_Icc.mpr ⟨gt.le,le⟩,gt,vervain_power kp step small⟩)

#print axioms vervain_power
#print axioms vervain_outside

end FiveSeedForest
