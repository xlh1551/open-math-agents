import CallunaDescent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n c d p t x : ℕ} {S : Finset ℕ}

theorem cln_finish (D : Data n S) (seed : ArnSeed n S c) (big : 13≤t)
    (dv : t∣c) (high : ∀ q : ℕ,q.Prime → q∣c → q≤t)
    (paid : clnCost d n S p≤clnCost d n S t) (xp : 1≤x) (size : t≤p^x)
    (bound : x^d≤2^(clnCost d n S t-clnCost d n S p)) :
    ∃ m : ℕ,1≤m ∧ c≤p^m ∧ m^d≤2^(clnCost d n S c-clnCost d n S p) := by
  obtain ⟨k,kp,step,price⟩ := cln_top D seed big dv high d
  have room : clnCost d n S t-clnCost d n S p+d*(k-1)≤
      clnCost d n S c-clnCost d n S p := by omega
  refine ⟨x*k,xp.trans (Nat.le_mul_of_pos_right _ kp),?_,?_⟩
  · exact step.trans ((Nat.pow_le_pow_left size k).trans_eq (pow_mul p x k).symm)
  rw [mul_pow]
  apply (Nat.mul_le_mul bound (clt_outer d k kp)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) room

#print axioms cln_finish

end FiveSeedForest
