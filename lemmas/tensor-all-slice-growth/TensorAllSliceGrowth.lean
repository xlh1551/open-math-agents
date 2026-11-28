import TensorSliceBlockInduction
import TensorThinTarget
import SliceBlockN3P3K0
import SliceBlockN3P3K2
import SliceBlockN4P4K1
import SliceBlockN4P4K3
import SliceBlockN5P5K0
import SliceBlockN5P5K2
import SliceBlockN6P6K1
import SliceBlockN6P6K3
import SliceBlockN5P4K0
import SliceBlockN5P4K2
import SliceBlockN6P4K1
import SliceBlockN6P4K3

namespace TensorAllSliceGrowth
open CriticalTensor TensorFixedSlice TensorUniformThinBorders TensorSliceBlock

private theorem thin3_0 (t : ℕ) (hn : 7≤3+4*t) :
    Thin (3+4*t-3) (0+2*t) := by
  have tile := add_foreign (p:=4) (n:=5) (b:=1) (by decide) SliceBlockN5P4K0.feasible 1
  have all := family (n:=3) (b:=0) (r:=1) (k:=0) SliceBlockN3P3K0.feasible tile t
  have a : 3+4*t-3+3=3+4*t := by omega
  have nz : (3+4*t-3)*(3+4*t-3+2)*(3+4*t-3+3)≠0 := by
    have pos : 0 < 3+4*t-3 := by omega
    positivity
  have cost : baseline (3+4*t-3) (0+2*t) = 1+0*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(0+2*t)-(3+4*t-3)=0 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

private theorem thin3_2 (t : ℕ) (hn : 7≤3+4*t) :
    Thin (3+4*t-3) (1+2*t) := by
  have tile := add_foreign (p:=4) (n:=5) (b:=2) (by decide) SliceBlockN5P4K2.feasible 1
  have all := family (n:=3) (b:=1) (r:=2) (k:=2) SliceBlockN3P3K2.feasible tile t
  have a : 3+4*t-3+3=3+4*t := by omega
  have nz : (3+4*t-3)*(3+4*t-3+2)*(3+4*t-3+3)≠0 := by
    have pos : 0 < 3+4*t-3 := by omega
    positivity
  have cost : baseline (3+4*t-3) (1+2*t) = 2+2*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(1+2*t)-(3+4*t-3)=2 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

private theorem thin4_1 (t : ℕ) (hn : 7≤4+4*t) :
    Thin (4+4*t-3) (1+2*t) := by
  have tile := add_foreign (p:=4) (n:=6) (b:=2) (by decide) SliceBlockN6P4K1.feasible 1
  have all := family (n:=4) (b:=1) (r:=2) (k:=1) SliceBlockN4P4K1.feasible tile t
  have a : 4+4*t-3+3=4+4*t := by omega
  have nz : (4+4*t-3)*(4+4*t-3+2)*(4+4*t-3+3)≠0 := by
    have pos : 0 < 4+4*t-3 := by omega
    positivity
  have cost : baseline (4+4*t-3) (1+2*t) = 2+1*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(1+2*t)-(4+4*t-3)=1 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

private theorem thin4_3 (t : ℕ) (hn : 7≤4+4*t) :
    Thin (4+4*t-3) (2+2*t) := by
  have tile := add_foreign (p:=4) (n:=6) (b:=3) (by decide) SliceBlockN6P4K3.feasible 1
  have all := family (n:=4) (b:=2) (r:=4) (k:=3) SliceBlockN4P4K3.feasible tile t
  have a : 4+4*t-3+3=4+4*t := by omega
  have nz : (4+4*t-3)*(4+4*t-3+2)*(4+4*t-3+3)≠0 := by
    have pos : 0 < 4+4*t-3 := by omega
    positivity
  have cost : baseline (4+4*t-3) (2+2*t) = 4+3*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(2+2*t)-(4+4*t-3)=3 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

private theorem thin5_0 (t : ℕ) (hn : 7≤5+4*t) :
    Thin (5+4*t-3) (1+2*t) := by
  have tile := add_foreign (p:=4) (n:=5) (b:=1) (by decide) SliceBlockN5P4K0.feasible 2
  have all := family (n:=5) (b:=1) (r:=1) (k:=0) SliceBlockN5P5K0.feasible tile t
  have a : 5+4*t-3+3=5+4*t := by omega
  have nz : (5+4*t-3)*(5+4*t-3+2)*(5+4*t-3+3)≠0 := by
    have pos : 0 < 5+4*t-3 := by omega
    positivity
  have cost : baseline (5+4*t-3) (1+2*t) = 1+0*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(1+2*t)-(5+4*t-3)=0 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

private theorem thin5_2 (t : ℕ) (hn : 7≤5+4*t) :
    Thin (5+4*t-3) (2+2*t) := by
  have tile := add_foreign (p:=4) (n:=5) (b:=2) (by decide) SliceBlockN5P4K2.feasible 2
  have all := family (n:=5) (b:=2) (r:=3) (k:=2) SliceBlockN5P5K2.feasible tile t
  have a : 5+4*t-3+3=5+4*t := by omega
  have nz : (5+4*t-3)*(5+4*t-3+2)*(5+4*t-3+3)≠0 := by
    have pos : 0 < 5+4*t-3 := by omega
    positivity
  have cost : baseline (5+4*t-3) (2+2*t) = 3+2*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(2+2*t)-(5+4*t-3)=2 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

private theorem thin6_1 (t : ℕ) (hn : 7≤6+4*t) :
    Thin (6+4*t-3) (2+2*t) := by
  have tile := add_foreign (p:=4) (n:=6) (b:=2) (by decide) SliceBlockN6P4K1.feasible 2
  have all := family (n:=6) (b:=2) (r:=2) (k:=1) SliceBlockN6P6K1.feasible tile t
  have a : 6+4*t-3+3=6+4*t := by omega
  have nz : (6+4*t-3)*(6+4*t-3+2)*(6+4*t-3+3)≠0 := by
    have pos : 0 < 6+4*t-3 := by omega
    positivity
  have cost : baseline (6+4*t-3) (2+2*t) = 2+1*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(2+2*t)-(6+4*t-3)=1 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

private theorem thin6_3 (t : ℕ) (hn : 7≤6+4*t) :
    Thin (6+4*t-3) (3+2*t) := by
  have tile := add_foreign (p:=4) (n:=6) (b:=3) (by decide) SliceBlockN6P4K3.feasible 2
  have all := family (n:=6) (b:=3) (r:=5) (k:=3) SliceBlockN6P6K3.feasible tile t
  have a : 6+4*t-3+3=6+4*t := by omega
  have nz : (6+4*t-3)*(6+4*t-3+2)*(6+4*t-3+3)≠0 := by
    have pos : 0 < 6+4*t-3 := by omega
    positivity
  have cost : baseline (6+4*t-3) (3+2*t) = 5+3*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(3+2*t)-(6+4*t-3)=3 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

/-- The two strip certificates hold for every eligible first dimension. -/
theorem all_pairs (n : ℕ) (hn : 7≤n) : ∃ b, b≤n ∧ n-3≤2*b ∧ Pair (n-3) b := by
  let t := (n-3)/4
  have decomp : n=3+4*t ∨ n=4+4*t ∨ n=5+4*t ∨ n=6+4*t := by dsimp [t]; omega
  rcases decomp with e|e|e|e
  · rw [e] at hn ⊢
    refine ⟨0+2*t,by omega,by omega,thin3_0 t hn,?_⟩
    simpa only [show 0+2*t+1=1+2*t by omega] using thin3_2 t hn
  · rw [e] at hn ⊢
    refine ⟨1+2*t,by omega,by omega,thin4_1 t hn,?_⟩
    simpa only [show 1+2*t+1=2+2*t by omega] using thin4_3 t hn
  · rw [e] at hn ⊢
    refine ⟨1+2*t,by omega,by omega,thin5_0 t hn,?_⟩
    simpa only [show 1+2*t+1=2+2*t by omega] using thin5_2 t hn
  · rw [e] at hn ⊢
    refine ⟨2+2*t,by omega,by omega,thin6_1 t hn,?_⟩
    simpa only [show 2+2*t+1=3+2*t by omega] using thin6_3 t hn

/-- The full second hypothesis of the accepted reduction, with the registered
rank and chart definitions and without any upper bound on either dimension. -/
theorem full_growth : TensorThinTarget.H2 := TensorThinTarget.h2_of_pairs all_pairs

end TensorAllSliceGrowth
#print axioms TensorAllSliceGrowth.all_pairs
#print axioms TensorAllSliceGrowth.full_growth
