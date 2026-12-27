import CanangaProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




noncomputable def cngNorm (b E i : ℕ) : ℚ :=
  (cngBlock b E i : ℚ) / 2^(b*i.totient)

def cngCorr (b j : ℕ) : ℚ := 1 + 1/(2:ℚ)^(b*j)

theorem cng_norm_pos (b E i : ℕ) : 0 < cngNorm b E i := by
  unfold cngNorm
  exact div_pos (by exact_mod_cast cng_block_pos b E i) (by positivity)

theorem cng_corr_pos (b j : ℕ) : 0 < cngCorr b j := by
  unfold cngCorr
  positivity

theorem cng_norm_product {b E j : ℕ} (odd : Odd (b*E))
    (sq : Squarefree (2^(b*E)+1)) (div : j ∣ E) :
    (∏ i ∈ j.divisors, cngNorm b E i) = cngCorr b j := by
  unfold cngNorm cngCorr
  rw [prod_div_distrib, ← Nat.cast_prod, cng_product odd sq div,
      prod_pow_eq_pow_sum, ← Finset.mul_sum, Nat.sum_totient]
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, add_div,
    div_self (by positivity)]

theorem cng_invert {b E i : ℕ} (odd : Odd (b*E))
    (sq : Squarefree (2^(b*E)+1)) (div : i ∣ E) :
    (∏ x ∈ i.divisorsAntidiagonal,
      (cngCorr b x.2)^(ArithmeticFunction.moebius x.1 : ℤ)) = cngNorm b E i := by
  have pos : 0 < i := Nat.pos_of_dvd_of_pos div (Nat.pos_of_mul_pos_left odd.pos)
  exact (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero
      {j : ℕ | j ∣ E} (fun _ _ h hj => dvd_trans h hj)
      (f := cngNorm b E) (g := cngCorr b)
      (fun j _ => (cng_norm_pos b E j).ne')
      (fun j _ => (cng_corr_pos b j).ne')).mp
    (fun _ _ h => cng_norm_product odd sq h) i pos div

#print axioms cng_norm_pos
#print axioms cng_corr_pos
#print axioms cng_norm_product
#print axioms cng_invert

end FiveSeedForest
