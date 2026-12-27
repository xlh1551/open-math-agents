import AndromedaGroups
import AndromedaProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem andm_small {p : ℕ} (pp : p.Prime) (large : 8192≤p) : angRate p ≤ 1/4096 := by
  have pq : 0<(p:ℚ) := by exact_mod_cast pp.pos
  have lb : 8192≤(p:ℚ) := by exact_mod_cast large
  have ub : ((angRoots p).card:ℚ)≤2 := by exact_mod_cast ang_two pp
  unfold angRate
  apply (div_le_iff₀ pq).mpr
  linarith only [lb,ub]

theorem andm_growth (r : ℕ) :
    4096*(r:ℚ) < (33/32:ℚ)^(23*(Nat.log 2 r+13)) := by
  have h : r < 2^(Nat.log 2 r+1) := Nat.lt_pow_succ_log_self (by decide) r
  have hq : (r:ℚ) < 2^(Nat.log 2 r+1) := by exact_mod_cast h
  calc
    _ < 4096*(2:ℚ)^(Nat.log 2 r+1) := mul_lt_mul_of_pos_left hq (by norm_num)
    _ = (2:ℚ)^(Nat.log 2 r+13) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem andm_mean {r : ℕ} (S : Finset ℕ)
    (pr : ∀ p∈S,Nat.Prime p ∧ 8192≤p ∧ p≤2^(2*r)) (large : 1024 ≤ Nat.log 2 r) :
    (∑ p∈S,angRate p) ≤ 47*(Nat.log 2 r:ℚ)/64 := by
  have rp : 0<r := by
    by_contra! h
    have z : r=0 := by omega
    simp [z] at large
  have sm (p : ℕ) (hp : p∈S) : angRate p ≤ 1/4096 :=
    andm_small (pr p hp).1 (pr p hp).2.1
  have bound : (∑ p∈S,angRate p) < 129/4096*((23*(Nat.log 2 r+13):ℕ):ℚ) := by
    by_contra! bad
    have h := andm_groups angRate andm_rate S sm _ bad
    exact (andm_growth r).not_ge (h.trans (andm_euler S (fun p hp =>
      ⟨(pr p hp).1,le_trans (by decide) (pr p hp).2.1,(pr p hp).2.2⟩) rp))
  have lq : (1024:ℚ)≤Nat.log 2 r := by exact_mod_cast large
  push_cast at bound
  linarith only [lq,bound]

#print axioms andm_small
#print axioms andm_growth
#print axioms andm_mean

end FiveSeedForest
