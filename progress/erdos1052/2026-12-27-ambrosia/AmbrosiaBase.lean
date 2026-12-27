import AmaryllisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {B R r J E : ℕ} {z : ℕ×ℕ}

noncomputable def ambSet (R r J : ℕ) : Finset (ℕ×ℕ) :=
  (alcPairs (2*R) 0 0 J).filter fun z =>
    2^(31*r)<z.1 ∧ z.1<J ∧ z.2<J ∧ z∉amyBad R r J

theorem amb_sub (R r J : ℕ) : ambSet R r J⊆alcPairs (2*R) 0 0 J :=
  filter_subset _ _

theorem amb_period (cover : ∀ p : ℕ,p.Prime → p≤B → p∣16*R) :
    ∀ p : ℕ,p.Prime → p≤B → p∣2*R := by
  intro p pp small
  rcases pp.dvd_mul.mp (cover p pp small) with left|right
  · have two : p∣2 := pp.dvd_of_dvd_pow (show p∣2^4 from left)
    exact dvd_mul_of_dvd_left two _
  exact dvd_mul_of_dvd_right right _

theorem amb_norm (R : ℕ) (z : ℕ×ℕ) :
    alcNorm (2*R) 0 0 z=allmNorm (16*R*z.1,16*R*z.2+1) := by
  rw [alc_identity]
  simp only [alcU,alcV,zero_add,allmNorm]
  ring

theorem amb_phase (R : ℕ) (z : ℕ×ℕ) :
    alcNorm (2*R) 0 0 z ≡ 1 [MOD 16*R] := by
  rw [show 16*R=8*(2*R) by ring]
  exact allm_phase (2*R) z

-- Keeping the first index above the sieve cutoff puts every possible
-- near-height prime safely above that same cutoff.
theorem amb_high (rp : 0<R) (hz : z∈ambSet R r J) (eq : alcNorm (2*R) 0 0 z=E) :
    256*2^(31*r)<E := by
  have lo := (mem_filter.mp hz).2.1
  have idx : 2^(31*r)<R*z.1 := lo.trans_le (Nat.le_mul_of_pos_left _ rp)
  have pos : 0<(2:ℕ)^(31*r) := by positivity
  have high : 16*2^(31*r)<16*R*z.1 := by rw [mul_assoc];omega
  have sq : 16*(16*R*z.1)≤(16*R*z.1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [amb_norm] at eq
  simp only [allmNorm] at eq
  omega

#print axioms amb_sub
#print axioms amb_period
#print axioms amb_norm
#print axioms amb_phase
#print axioms amb_high

end FiveSeedForest
