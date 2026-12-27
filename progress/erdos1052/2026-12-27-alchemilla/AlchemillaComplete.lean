import AlchemillaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open FiveNoFive FiveSuccessorCatalog

theorem alc_endpoints (K B L N m : ℕ) :
    ∃ H₀ : ℕ, ∀ H≥H₀, ∃ W : Finset ℕ, H^m≤W.card^(m+1) ∧
      (∀ E∈W, B+L<E ∧ E≤H ∧ E%8=1 ∧
        (∀ p : ℕ, p.Prime → p∣E → N<p ∧ p%6=1) ∧
        ∀ h : ℕ, h.Prime → 4*h≤E+1 → 4*h+K*Nat.log 2 E+L≤E) ∧
      ∀ E∈W, ∀ F∈W, E<F → E+L<F := by
  obtain ⟨H₀,params⟩ := ajg_parameters (256*(m+1)*K+3) B L N m
  refine ⟨H₀+1,?_⟩
  intro H high
  obtain ⟨D,R,t,x,ht,xx,cut,cd,rr,rx,room,smooth,big,mass,lower,upper⟩ :=
    params H (by omega)
  obtain ⟨P,X,Y,grid⟩ := ajg_grid (by omega : 3≤256*(m+1)*K+3) ht xx cut cd rr rx room smooth
  exact alc_window grid big mass lower upper (Nat.pow_log_le_self 2 (by omega : H≠0))
    (Nat.lt_pow_succ_log_self (by decide) H)

theorem alc_blocks (K B L N m : ℕ) :
    ∃ H₀ : ℕ, ∀ H≥H₀, ∃ W : Finset ℕ, H^m≤W.card^(m+1) ∧
      (∀ E∈W, B+L<E ∧ E≤H ∧ E%8=1 ∧
        (∀ p : ℕ, p.Prime → p∣E → N<p ∧ p%6=1) ∧
        ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
          padicValNat 2 n≤E → E≤padicValNat 2 n+L →
          4*bayHeight d+K*Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n) ∧
      ∀ E∈W, ∀ F∈W, E<F → E+L<F := by
  obtain ⟨H₀,points⟩ := alc_endpoints K B L N m
  refine ⟨H₀,?_⟩
  intro H high
  obtain ⟨W,count,good,apart⟩ := points H high
  refine ⟨W,count,?_,apart⟩
  intro E mem
  obtain ⟨above,under,phase,eligible,hole⟩ := good E mem
  refine ⟨above,under,phase,eligible,?_⟩
  intro n d S D free right left
  have := fern_candidate D free
  have bound := hole (bayHeight d) (camellia_leaf D free).2.1 (by omega)
  have scale := Nat.mul_le_mul_left K (Nat.log_mono_right (b:=2) right)
  omega

#print axioms alc_endpoints
#print axioms alc_blocks

end FiveSeedForest
