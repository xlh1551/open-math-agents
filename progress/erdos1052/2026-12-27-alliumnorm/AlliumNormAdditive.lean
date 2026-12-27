import AlliumNormValues

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open FiveNoFive FiveSuccessorCatalog

variable {E K L N h n d : ℕ} {S : Finset ℕ}

-- A=(E-1)/4 is a multiple of four.  For h=1 mod 4 the difference A-h
-- is at least three. A small prime dividing that difference also divides h.
theorem allm_gap (phase : E%16=1)
    (hits : ∀ p : ℕ, p.Prime → p≤N → E ≡ 1 [MOD 4*p])
    (prime : h.Prime) (res : h%4=1) (large : N<h) (top : 4*h≤E+1) :
    4*h+4*N+1<E := by
  let w := E/4-h
  have step : E=4*(w+h)+1 := by unfold w;omega
  have low : 3≤w := by unfold w;omega
  by_contra! bad
  obtain ⟨p,pp,dv⟩ := Nat.exists_prime_and_dvd (show w≠1 by omega)
  have pw := Nat.le_of_dvd (by omega : 0<w) dv
  have md : 4*(w+h)+1 ≡ 0+1 [MOD 4*p] := by
    rw [←step,zero_add]
    exact hits p pp (by omega)
  have cut : 4*p∣4*(w+h) := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 md)
  have more : p∣w+h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) cut
  have ph := (Nat.dvd_add_right dv).mp more
  rcases (Nat.dvd_prime prime).mp ph with one|eq
  · exact pp.ne_one one
  · omega

theorem allm_height (D : Data n S) (free : CamelliaFree n S d)
    (phase : E%16=1)
    (hits : ∀ p : ℕ, p.Prime → p≤K+L → E ≡ 1 [MOD 4*p])
    (high : 13*(K+L)+160≤padicValNat 2 n)
    (right : padicValNat 2 n≤E) (left : E≤padicValNat 2 n+L) :
    4*bayHeight d+K≤padicValNat 2 n := by
  by_contra! bad
  have near : 3*padicValNat 2 n+40≤13*bayHeight d := by omega
  have res := ado_phase D free near
  have top := fern_candidate D free
  have hole := allm_gap phase hits (camellia_leaf D free).2.1 res (by omega) (by omega)
  omega

theorem allm_blocks (K B L N : ℕ) :
    ∃ C H₀ : ℕ, 0<C ∧ ∀ H≥H₀, ∃ W : Finset ℕ, H≤C*W.card*(Nat.log 2 H+1) ∧
      (∀ E∈W, B+L<E ∧ E≤H ∧ E%16=1 ∧
        (∀ p : ℕ, p.Prime → p≤N → E ≡ 1 [MOD 4*p]) ∧
        (∀ p : ℕ, p.Prime → p∣E → N<p ∧ p%6=1) ∧
        (∀ h : ℕ, h.Prime → h%4=1 → 4*h≤E+1 → 4*h+K+L≤E) ∧
        ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
          padicValNat 2 n≤E → E≤padicValNat 2 n+L →
          4*bayHeight d+K≤padicValNat 2 n) ∧
      ∀ E∈W, ∀ F∈W, E<F → E+L<F := by
  obtain ⟨C,H₀,pos,points⟩ := allm_values (B+13*(K+L)+160) L (N+K+L)
  refine ⟨C,H₀,pos,?_⟩
  intro H high
  obtain ⟨W,count,good,apart⟩ := points H high
  refine ⟨W,count,?_,apart⟩
  intro E he
  obtain ⟨above,under,phase,hits,eligible⟩ := good E he
  have small : ∀ p : ℕ, p.Prime → p≤K+L → E ≡ 1 [MOD 4*p] :=
    fun p pp le => hits p pp (by omega)
  refine ⟨by omega,under,phase,fun p pp le => hits p pp (by omega),?_,?_,?_⟩
  · intro p pp dv
    obtain ⟨big,res⟩ := eligible p pp dv
    exact ⟨by omega,res⟩
  · intro h prime res top
    by_cases large : K+L<h
    · have := allm_gap phase small prime res large top
      omega
    · omega
  intro n d S D free right left
  exact allm_height D free phase small (by omega) right left

#print axioms allm_gap
#print axioms allm_height
#print axioms allm_blocks

end FiveSeedForest
