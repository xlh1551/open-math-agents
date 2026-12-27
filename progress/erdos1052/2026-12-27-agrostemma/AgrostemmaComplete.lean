import AgrostemmaGrowth
import AgrostemmaBuild
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H K L M N P R T X Y a b c d h i j k m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

-- The endpoint and the gap for prime heights exist without any Data hypothesis.
theorem ags_endpoints (K B L N : ℕ) :
    ∃ E : ℕ, B+L<E ∧ E%8=1 ∧
      (∀ p : ℕ, p.Prime → p∣E → N<p ∧ p%6=1) ∧
      ∀ h : ℕ, h.Prime → 4*h≤E+1 → 4*h+K*Nat.log 2 E+L≤E := by
  obtain ⟨D,R,t,x,ht,xx,cut,cd,rr,rx,room,smooth,big⟩ := ags_parameters (12*K+3) B L N
  obtain ⟨X,Y,lo,hi,small,rem,eligible,excl⟩ :=
    ags_build (by omega : 3≤12*K+3) ht xx cut cd rr rx room smooth
  obtain ⟨above,cap⟩ := ags_size (by omega : 16≤x) lo hi small
  refine ⟨agsNorm X Y,by omega,rem,?_,?_⟩
  · intro p pp dv
    obtain ⟨gt,res⟩ := eligible p pp dv
    exact ⟨by omega,res⟩
  intro h pp top
  have bound := excl h pp top
  have lg := Nat.log_lt_of_lt_pow (by omega : agsNorm X Y≠0) cap
  have saving := Nat.mul_le_mul_left K lg.le
  have budget := ags_budget K L x (by omega)
  omega

theorem ags_blocks (K B L N : ℕ) :
    ∃ E : ℕ, B+L<E ∧ E%8=1 ∧
      (∀ p : ℕ, p.Prime → p∣E → N<p ∧ p%6=1) ∧
      ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
        padicValNat 2 n≤E → E≤padicValNat 2 n+L →
        4*bayHeight d+K*Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n := by
  obtain ⟨E,above,rem,eligible,hole⟩ := ags_endpoints K B L N
  refine ⟨E,above,rem,eligible,?_⟩
  intro n d S D free right left
  have := fern_candidate D free
  have bound := hole (bayHeight d) (camellia_leaf D free).2.1 (by omega)
  have scale := Nat.mul_le_mul_left K (Nat.log_mono_right (b:=2) right)
  omega

#print axioms ags_endpoints
#print axioms ags_blocks

end FiveSeedForest
