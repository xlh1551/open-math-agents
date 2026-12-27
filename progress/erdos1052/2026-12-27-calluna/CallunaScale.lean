import CallunaResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {K : ℕ}

def clnScale (K : ℕ) := 2^((Nat.log2 K-7)/7)

theorem cln_overhead (d : ℕ) (dp : 1≤d) :
    d*((cltCut d+1)*d^5+cltCut d)≤31*d^7 := by
  have first : cltCut d+1≤16*d := by unfold cltCut;omega
  have last : cltCut d≤15*d := by unfold cltCut;omega
  have power : d≤d^6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right dp (by decide : 1≤6)
  calc
    _ ≤ d*((16*d)*d^5+15*d^6) := Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul_right _ first) (last.trans (Nat.mul_le_mul_left _ power)))
    _ = _ := by ring

theorem cln_budget (start : 128≤K) :
    let d := clnScale K
    1≤d ∧ 128*d^7≤K ∧ K<4^7*d^7 := by
  intro d
  have nz : K≠0 := by omega
  have lo : 7≤Nat.log2 K := (Nat.le_log2 nz).mpr start
  refine ⟨by unfold d clnScale;exact Nat.two_pow_pos _,?_,?_⟩
  · unfold d clnScale
    rw [show (128:ℕ)=2^7 by decide,←pow_mul,←pow_add]
    exact (Nat.le_log2 nz).mp (by omega)
  unfold d clnScale
  rw [show (4:ℕ)^7=2^14 by decide,←pow_mul,←pow_add]
  apply lt_of_not_ge
  intro h
  have := (Nat.le_log2 nz).mpr h
  omega

theorem cln_round {d m L : ℕ} (dp : 0<d) (lim : m^d≤2^L) :
    let u := L/d+1
    m≤2^u ∧ u*d≤L+d := by
  intro u
  have split := Nat.div_add_mod L d
  have small := Nat.mod_lt L dp
  have step : u*d=d*(L/d)+d := by unfold u;rw [add_mul,one_mul,mul_comm (L/d)]
  refine ⟨?_,by omega⟩
  apply (Nat.pow_le_pow_iff_left dp.ne').mp
  rw [←pow_mul]
  exact lim.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem cln_rate {d m : ℕ} (dp : 1≤d) (low : 128*d^7≤K) (high : K<4^7*d^7)
    (size : m^d≤2^(K-3+d*((cltCut d+1)*d^5+cltCut d))) :
    ∃ u : ℕ,m≤2^u ∧ u^7≤5^7*K^6 := by
  have extra := cln_overhead d dp
  have small : d≤d^7 := by
    simpa only [pow_one] using Nat.pow_le_pow_right dp (by decide : 1≤7)
  have lim : m^d≤2^(K+31*d^7) := size.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨bound,step⟩ := cln_round dp lim
  let u := (K+31*d^7)/d+1
  have estimate : 4*(u*d)≤5*K := by unfold u;omega
  refine ⟨u,bound,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0<4^7*d^7 by positivity)
  calc
    _ = (4*(u*d))^7 := by ring
    _ ≤ (5*K)^7 := Nat.pow_le_pow_left estimate _
    _ = K*(5^7*K^6) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ high.le

#print axioms cln_overhead
#print axioms cln_budget
#print axioms cln_round
#print axioms cln_rate

end FiveSeedForest
