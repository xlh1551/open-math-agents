import AlnusCorrelation
import AlnusReceiver

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {M δ p N : ℕ} {A B : Finset ℕ} {S : ℕ → Finset (ℕ×ℕ)} {z : ℕ×ℕ}

variable {D : Finset (Finset ℕ)} {W : Finset (ℕ×ℕ)} {r : ℕ}

theorem aln_sieve
    (primes : ∀ A∈D, ∀ p∈A, Nat.Prime p ∧ 3<p ∧ ¬p∣M ∧ ¬p∣δ)
    (period : ∀ A∈D, ∀ B∈D, ∏ p∈A∪B,p ≤ N)
    (width : ∀ A∈D, ∀ B∈D, (A∪B).card≤r)
    (sub : W⊆alnBox N)
    (safe : ∀ z∈W, ∀ A∈D, ∀ p∈A, ¬allmNorm (M*z.1,M*z.2+1) ≡ δ [MOD p]) :
    (W.card:ℚ)*(∑ A∈D,alnMass A)^2 ≤
      (N:ℚ)^2*(∑ A∈D,alnMass A)+(D.card:ℚ)^2*(3*N*2^r) := by
  have pick (p : ℕ) : ∃ S, (p.Prime ∧ 3<p ∧ ¬p∣M ∧ ¬p∣δ) → AlnHits M δ p S := by
    by_cases hp : p.Prime ∧ 3<p ∧ ¬p∣M ∧ ¬p∣δ
    · obtain ⟨S,hs⟩ := aln_hits hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      exact ⟨S,fun _ => hs⟩
    exact ⟨∅,fun h => (hp h).elim⟩
  choose S valid using pick
  have ok (A : Finset ℕ) (ha : A∈D) : AlnReady M δ S A := by
    intro p hp
    have h := primes A ha p hp
    exact ⟨h.1,h.2.1,valid p h⟩
  refine aln_receive (f:=alnTerm S) ?_ sub ?_
  · intro A ha B hb
    exact (aln_correlation (ok A ha) (ok B hb) (period A ha B hb)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (width A ha B hb)) (by positivity)))
  intro z hz A ha
  exact prod_congr rfl fun p hp =>
    aln_survivor (valid p (primes A ha p hp)) (safe z hz A ha p hp)

theorem aln_prime_sieve
    (primes : ∀ A∈D, ∀ p∈A, Nat.Prime p ∧ 3<p ∧ ¬p∣M ∧ ¬p∣δ)
    (period : ∀ A∈D, ∀ B∈D, ∏ p∈A∪B,p ≤ N)
    (width : ∀ A∈D, ∀ B∈D, (A∪B).card≤r)
    (sub : W⊆alnBox N)
    (candidates : ∀ z∈W, ∃ h : ℕ, h.Prime ∧ allmNorm (M*z.1,M*z.2+1)=4*h+δ ∧
      ∀ A∈D, ∀ p∈A, p<h) :
    (W.card:ℚ)*(∑ A∈D,alnMass A)^2 ≤
      (N:ℚ)^2*(∑ A∈D,alnMass A)+(D.card:ℚ)^2*(3*N*2^r) := by
  refine aln_sieve primes period width sub ?_
  intro z hz A ha p hp
  obtain ⟨h,pr,eq,above⟩ := candidates z hz
  have gp := primes A ha p hp
  exact aln_prime_avoid gp.1 gp.2.1 pr (above A ha p hp) eq

#print axioms aln_sieve
#print axioms aln_prime_sieve

end FiveSeedForest
