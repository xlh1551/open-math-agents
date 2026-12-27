import AngelicaValues

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open FiveNoFive FiveSuccessorCatalog

theorem agl_blocks (B L N : ℕ) :
    ∃ C H₀ : ℕ, 0<C ∧ ∀ H≥H₀, ∃ W : Finset ℕ, H^4≤C*W.card^4*(Nat.log 2 H)^3 ∧
      (∀ E∈W, B+L<E ∧ E≤H ∧ E%16=1 ∧
        4*E.primeFactors.card≤3*Nat.log 2 (Nat.log 2 E) ∧
        (∀ p : ℕ, p.Prime → p≤N → E ≡ 1 [MOD 4*p]) ∧
        (∀ p : ℕ, p.Prime → p∣E → N<p ∧ p%6=1) ∧
        (∀ h : ℕ, h.Prime → h%4=1 → 4*h≤E+1 → 128*h+33*Nat.log 2 E+32*L≤32*E) ∧
        ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
          padicValNat 2 n≤E → E≤padicValNat 2 n+L →
          128*bayHeight d+33*Nat.log 2 (padicValNat 2 n)≤32*padicValNat 2 n ∧
          4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n) ∧
      ∀ E∈W, ∀ F∈W, E<F → E+L<F := by
  obtain ⟨C,H₀,pos,points⟩ := agl_endpoints B L N
  refine ⟨C,H₀,pos,?_⟩
  intro H high
  obtain ⟨W,count,good,apart⟩ := points H high
  refine ⟨W,count,?_,apart⟩
  intro E he
  obtain ⟨above,under,phase,factors,hits,eligible,gap⟩ := good E he
  refine ⟨above,under,phase,factors,hits,eligible,gap.2,?_⟩
  intro n d S D free right left
  have strong := amb_height D free right left gap
  exact ⟨strong,by omega⟩

#print axioms agl_blocks

end FiveSeedForest
