import WattleRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def wattleBand (M t : ℕ) := laurelBand M (wattleSet t)

theorem wattle_band_estimate (size : 3≤M) (le : t≤M) :
    89^t*(wattleBand M t).card≤1024*117^t := by
  have bd : (wattleBand M t).card≤4*(wattleSet t).card :=
    magnolia_wide_card size _ (fun q hq => (wattle_set_small hq).le.trans
      (Nat.pow_le_pow_right (by decide) le))
  nlinarith only [Nat.mul_le_mul_left (89^t) bd,wattle_total t]

theorem wattle_ratio (le : 2*t≤5*s) :
    (117^t)^76≤(89^t)^76*(2^s)^75 := by
  have frac : 117^38≤(89:ℕ)^38*2^15 := by decide
  have bd := Nat.pow_le_pow_left frac (2*t)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,show 38*(2*t)=t*76 by ring,
    pow_mul 117 t,pow_mul 89 t] at bd
  rw [←pow_mul (2:ℕ) s]
  exact bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem wattle_room (size : 32≤M) : 5*Nat.log 2 M<M := by
  have base (s : ℕ) (high : 5≤s) : 5*s<2^s := by
    induction s,high using Nat.le_induction with
    | base => decide
    | succ s hs ih => rw [pow_succ];omega
  exact (base _ (Nat.le_log_of_pow_le (by decide : 1<2) (show 2^5≤M from size))).trans_le
    (Nat.pow_log_le_self 2 (by omega))

theorem wattle_card (size : 32≤M) (le : 2*t≤5*Nat.log 2 M) :
    (wattleBand M t).card^76≤2^760*M^75 := by
  have bd := wattle_band_estimate (by omega : 3≤M) (by have := wattle_room size;omega : t≤M)
  have step := Nat.pow_le_pow_left bd 76
  rw [mul_pow,mul_pow,show (1024:ℕ)^76=2^760 by decide] at step
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(89^t)^76)
  apply step.trans
  apply (Nat.mul_le_mul_left _ (wattle_ratio le)).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (show M≠0 by omega)) 75))

#print axioms wattle_band_estimate
#print axioms wattle_ratio
#print axioms wattle_room
#print axioms wattle_card

end FiveSeedForest
