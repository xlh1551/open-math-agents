import AmaryllisFactor
import AmaryllisOdd

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {B R : ℕ}

theorem amy_half (rp : 0<R) (odd : Odd R) :
    2*alyEuler (16*R)=alyEuler R := by
  have miss : 2∉R.primeFactors := fun h =>
    (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  have eq : (16*R).primeFactors=insert 2 R.primeFactors := by
    rw [Nat.primeFactors_mul (by decide) rp.ne',
      show Nat.primeFactors 16={2} from
        Nat.primeFactors_prime_pow (show (4:ℕ)≠0 by decide) Nat.prime_two,singleton_union]
  unfold alyEuler
  rw [eq,prod_insert miss,←mul_assoc]
  norm_num

theorem amy_totient (rp : 0<R) (odd : Odd R) :
    (R.totient:ℚ)=2*R*alyEuler (16*R) := by
  rw [Nat.totient_eq_mul_prod_factors,mul_comm (2:ℚ),mul_assoc,amy_half rp odd]
  simp only [alyEuler,one_div]

-- The complete product over 3,5,...,2B+1 has a simple telescoping value.
theorem amy_telescope (B : ℕ) :
    (2*(B:ℚ)+1)*(∏ p∈amyOdds B,(1-(2:ℚ)/p))=1 := by
  unfold amyOdds
  rw [prod_image (show Set.InjOn (fun i : ℕ => 2*i+3) (↑(range B)) by
    intro i _ j _ same
    change 2*i+3=2*j+3 at same
    omega)]
  induction B with
  | zero => simp
  | succ B ih =>
    rw [prod_range_succ]
    have step : (2*(((B+1:ℕ):ℚ))+1)*(1-(2:ℚ)/((2*B+3:ℕ):ℚ))=2*(B:ℚ)+1 := by
      push_cast
      rw [show 2*((B:ℚ)+1)+1=2*B+3 by ring]
      field_simp
      ring
    rw [mul_left_comm,step,mul_comm]
    exact ih

theorem amy_lower (rp : 0<R) (odd : Odd R) (sub : R.primeFactors⊆amyOdds B) :
    (1:ℚ)≤(2*B+1)*(2*alyEuler (16*R))^2 := by
  have nonneg (p : ℕ) (hp : p∈amyOdds B) : (0:ℚ)≤1-2/(p:ℚ) := by
    have h : (3:ℚ)≤p := by exact_mod_cast amy_odd_low hp
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℚ)<p)).mpr (by linarith))
  rw [amy_half rp odd]
  have prodle : (∏ p∈amyOdds B,(1-(2:ℚ)/p))≤alyEuler R^2 := by
    have step : (∏ p∈amyOdds B,(1-(2:ℚ)/p))≤
        ∏ p∈R.primeFactors,(1-(2:ℚ)/p) :=
      prod_le_prod_of_subset_of_le_one sub nonneg (fun _ _ _ => sub_le_self _ (by positivity))
    apply step.trans
    rw [alyEuler,←prod_pow]
    apply prod_le_prod (fun _ hp => nonneg _ (sub hp))
    intro p _
    rw [show (2:ℚ)/p=2*(1/(p:ℚ)) by ring]
    nlinarith only [sq_nonneg (1/(p:ℚ))]
  exact (amy_telescope B).symm.le.trans (mul_le_mul_of_nonneg_left prodle (by positivity))

theorem amy_period (big : 2^64≤B) :
    ∃ R : ℕ, B≤R ∧ Odd R ∧ (∀ p : ℕ,p.Prime → p≤B → p∣16*R) ∧
      (10000:ℚ)≤B*alyEuler (16*R) := by
  have bp : 2≤B := (by decide : 2≤(2:ℕ)^64).trans big
  obtain ⟨R,br,odd,cover,sub⟩ := amy_odd bp
  refine ⟨R,br,odd,cover,?_⟩
  have comp := amy_lower (by omega : 0<R) odd sub
  have blo : (12*10000^2:ℚ)≤B := by
    exact_mod_cast (show 12*10000^2≤B from (by decide : 12*10000^2≤(2:ℕ)^64).trans big)
  have le : 2*(B:ℚ)+1≤3*B := by linarith
  have scaled := mul_le_mul_of_nonneg_left
    (comp.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))) (Nat.cast_nonneg (α:=ℚ) B)
  have pos := aly_euler_pos (16*R)
  by_contra! small
  have diff := mul_pos (sub_pos.mpr small) (show 0<(10000:ℚ)+B*alyEuler (16*R) by positivity)
  nlinarith only [diff,blo,scaled]

#print axioms amy_half
#print axioms amy_totient
#print axioms amy_telescope
#print axioms amy_lower
#print axioms amy_period

end FiveSeedForest
