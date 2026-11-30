import FiveBinaryForestInterval
import FiveNoFivePrimeBlocks
import FivePrice361AbundanceBudget

namespace FiveSeedForest
open FiveNoFive FermatSquarefree Finset
set_option maxHeartbeats 1400000

private theorem dyadic361 {k d : ℕ} {A : ℚ} (alo : 1 ≤ A) (ahi : A < 2)
    (mass : 1083*(2:ℚ)^k=((2:ℚ)^d+1)*A) : A < (1083:ℚ)/1024 := by
  have kpos : (0:ℚ) < 2^k := by positivity
  have klo : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have dpos : (0:ℚ) < 2^d := by positivity
  have dle : d ≤ k+10 := by
    by_contra! h
    have p := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show k+11≤d by omega)
    rw [pow_add] at p
    norm_num at p
    have cap := le_mul_of_one_le_right (show (0:ℚ) ≤ (2:ℚ)^d+1 by positivity) alo
    linarith
  have dge : k+10 ≤ d := by
    by_contra! h
    have p := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show d≤k+9 by omega)
    rw [pow_add] at p
    norm_num at p
    have cap := mul_lt_mul_of_pos_left ahi (show (0:ℚ) < (2:ℚ)^d+1 by positivity)
    linarith
  have exactD : d=k+10 := le_antisymm dle dge
  rw [exactD,pow_add] at mass
  norm_num at mass
  have small : (2:ℚ)^k*(1024*A) < (2:ℚ)^k*1083 := by nlinarith only [alo,mass]
  have := (mul_lt_mul_iff_right₀ kpos).mp small
  linarith

/-- For price 361 and a prime index, the prime-block formula gives a strict
rational upper bound on the successor-to-prime product. -/
theorem prime_price361_abundance_cap {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d ∣ padicValNat 2 n) (hp : d.Prime) (p2 : d ≠ 2)
    (price : (∏s∈S,s^charge (blockForest n S d) s)=361) :
    abundance (blockForest n S d) < (1083:ℚ)/1024 := by
  classical
  let T := blockForest n S d
  have divF : block d ∣ 2^(padicValNat 2 n)+1 := (block_dvd hp.pos).trans (binary_lift D ids)
  have scaled : (payment S T:ℚ) = (block d:ℚ)*abundance T := payment_scaled D divF
  have paymentCap : payment S T < 2*block d := (payment_interval D divF).2.1
  have rationalCap : (payment S T:ℚ) < 2*(block d:ℚ) := by exact_mod_cast paymentCap
  have formula : 3*(block d:ℚ)=(2:ℚ)^d+1 := by
    exact_mod_cast (prime_block_formula hp p2)
  have blockPos : (0:ℚ) < block d := by
    linarith [show (0:ℚ) ≤ 2^d by positivity]
  rw [scaled,mul_comm (2:ℚ)] at rationalCap
  have ahi := (mul_lt_mul_iff_right₀ blockPos).mp rationalCap
  have alo : 1 ≤ abundance T := one_le_prod (fun r _ => le_add_of_nonneg_right (by positivity))
  have no2 : 2 ∉ S := fun m => ((D.repeated 2).mp m).2.1 rfl
  have paymentEq : payment S T = 2^(charge T 2)*361 := by
    unfold payment
    rw [prod_insert no2]
    exact congrArg (fun x : ℕ => 2^(charge T 2)*x) price
  have payRat : (payment S T:ℚ)=2^(charge T 2)*361 := by exact_mod_cast paymentEq
  rw [payRat] at scaled
  apply dyadic361 alo ahi (d:=d) (k:=charge T 2)
  calc
    _ = 3 * ((2:ℚ)^(charge T 2)*361) := by ring
    _ = (3*(block d:ℚ))*abundance T := by rw [scaled]; ring
    _ = _ := by rw [formula]

theorem prime_price361_extra_vertex_ge {n d r : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d ∣ padicValNat 2 n) (hp : d.Prime) (p2 : d ≠ 2)
    (price : (∏s∈S,s^charge (blockForest n S d) s)=361)
    (h31 : 31 ∈ blockForest n S d) (h61 : 61 ∈ blockForest n S d)
    (h127 : 127 ∈ blockForest n S d) (hr : r ∈ blockForest n S d)
    (nr31 : r ≠ 31) (nr61 : r ≠ 61) (nr127 : r ≠ 127) :
    6022 ≤ r := by
  classical
  have ro : r ∈ ordinary n S := (mem_filter.mp hr).1
  have rp := (Nat.prime_of_mem_primeFactors (mem_filter.mp ro).1).pos
  exact price361_exact_extra_vertex_bound h31 h61 h127
    (prime_price361_abundance_cap D ids hp p2 price).le hr rp nr31 nr61 nr127

end FiveSeedForest

#print axioms FiveSeedForest.prime_price361_abundance_cap
#print axioms FiveSeedForest.prime_price361_extra_vertex_ge
