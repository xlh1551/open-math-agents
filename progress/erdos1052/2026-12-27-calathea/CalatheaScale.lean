import CalatheaResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {K : ℕ}

def cltScale (K : ℕ) := (Nat.log2 K-8)/8

theorem clt_overhead (d : ℕ) (dp : 1≤d) :
    d*(cltB d+cltCut d)≤2^(8*d+4) := by
  have scale : cltCut d≤(2:ℕ)^(7*d) := by
    unfold cltCut
    induction d,dp using Nat.le_induction with
    | base => decide
    | succ d hd ih =>
      rw [Nat.mul_succ 7 d,pow_add,show (2:ℕ)^7=128 by decide]
      omega
  have price : cltB d≤11*(2:ℕ)^(7*d) := by
    unfold cltB
    rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  calc
    _ ≤ 2^d*(16*2^(7*d)) :=
      Nat.mul_le_mul (Nat.lt_two_pow_self.le) (by omega)
    _ = 2^(d+4+7*d) := by
      rw [pow_add 2 (d+4),pow_add 2 d 4,mul_assoc,show (2:ℕ)^4=16 by decide]
    _ = 2^(8*d+4) := by rw [show d+4+7*d=8*d+4 by omega]

theorem clt_budget (start : 2^16≤K) :
    let d := cltScale K
    1≤d ∧ 16*(d*(cltB d+cltCut d))≤K ∧ Nat.log2 K≤23*d ∧
    (2^128≤K → Nat.log2 K≤9*d) := by
  intro d
  have nonzero : K≠0 := by omega
  have lb : 16≤Nat.log2 K := (Nat.le_log2 nonzero).mpr start
  have dp : 1≤d := by unfold d cltScale;omega
  refine ⟨dp,?_,by unfold d cltScale;omega,?_⟩
  · have bound : 8*d+4+4≤Nat.log2 K := by unfold d cltScale;omega
    have step := (Nat.le_log2 nonzero).mp bound
    rw [pow_add 2 (8*d+4) 4,mul_comm] at step
    exact (Nat.mul_le_mul_left 16 (clt_overhead d dp)).trans step
  intro strong
  have high : 128≤Nat.log2 K := (Nat.le_log2 nonzero).mpr strong
  unfold d cltScale
  omega

theorem clt_rate {d m : ℕ} (mp : 1≤m) (size : m^d≤2^(K-3+d*(cltB d+cltCut d)))
    {v L : ℕ}
    (width : Nat.log2 K≤v*d) (limit : v*(K-3+d*(cltB d+cltCut d))≤L) :
    m^(Nat.log2 K)≤2^L := by
  calc
    _ ≤ m^(v*d) := Nat.pow_le_pow_right mp width
    _ = (m^d)^v := by rw [mul_comm v d,pow_mul]
    _ ≤ (2^(K-3+d*(cltB d+cltCut d)))^v := Nat.pow_le_pow_left size _
    _ = 2^(v*(K-3+d*(cltB d+cltCut d))) := by rw [←pow_mul,mul_comm _ v]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) limit

#print axioms clt_overhead
#print axioms clt_budget
#print axioms clt_rate

end FiveSeedForest
