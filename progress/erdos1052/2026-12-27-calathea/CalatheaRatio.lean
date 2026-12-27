import CalatheaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

variable {n d t f a b F G k L : ℕ} {S T W V : Finset ℕ}

-- For the given n, the entire product of reciprocal abundances is 1/2.
-- Each ordinary side forest uses only a subset of those factors.
theorem clt_floor (D : Data n S) (sub : T⊆ordinary n S) : 1/2≤arnRatio T := by
  let g := fun p : ℕ => p^n.factorization p
  let h := fun p : ℕ => (g p:ℚ)/((1+g p:ℕ):ℚ)
  have full : (∏ p∈n.primeFactors,h p)=1/2 := by
    have left : (∏ p∈n.primeFactors,g p)=n := (Nat.prod_primeFactors_pow_factorization D.perfect.2.ne').symm
    have right : (∏ p∈n.primeFactors,(1+g p))=2*n := prod_eq_two_mul D.perfect
    have np : 0<(n:ℚ) := by exact_mod_cast D.perfect.2
    unfold h
    rw [prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,left,right,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have inc : T⊆n.primeFactors := fun _ m => (mem_filter.mp (sub m)).1
  have drop : (∏ p∈n.primeFactors,h p)≤∏ p∈T,h p := by
    apply prod_le_prod_of_subset_of_le_one inc
    · intro p _
      unfold h
      positivity
    intro p _ _
    unfold h
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (show g p≤1+g p by omega)
  rw [←full]
  apply le_trans drop
  apply le_of_eq
  unfold arnRatio
  apply prod_congr rfl
  intro p pm
  obtain ⟨m,ne,out⟩ := mem_filter.mp (sub pm)
  have eq := simple D (Nat.prime_of_mem_primeFactors m) ne (Nat.dvd_of_mem_primeFactors m) out
  unfold h g
  rw [eq,pow_one,Nat.add_comm 1,Nat.cast_add,Nat.cast_one]

theorem clt_ratio_le (inc : T⊆W) : arnRatio W≤arnRatio T := by
  unfold arnRatio
  exact prod_le_prod_of_subset_of_le_one inc (fun _ _ => by positivity)
    (fun _ _ _ => (div_le_one (by positivity)).mpr (by linarith))

theorem clt_price (D : Data n S) (pos : 0<F) (clean : ∀ s∈insert 2 S,¬s∣F)
    (cap : F*shiftProduct (forest (ordinary n S) F)∣2*n) :
    let Y := forest (ordinary n S) F
    arnRatio Y=(F:ℚ)/((ascPay S Y:ℕ):ℚ) := by
  intro Y
  have balance : F*shiftProduct Y=ascPay S Y*(∏ q∈Y,q) := arn_balance D pos clean cap
  have nz : 0<ascPay S Y := prod_pos fun s sm => pow_pos (asc_base D.shape sm).pos _
  have cast : (F:ℚ)*(∏ q∈Y,((q:ℚ)+1)) = (ascPay S Y:ℚ)*∏ q∈Y,(q:ℚ) := by
    change F*(∏ q∈Y,(q+1)) = ascPay S Y*∏ q∈Y,q at balance
    have lifted := congrArg (Nat.cast : ℕ→ℚ) balance
    push_cast at lifted
    exact lifted
  unfold arnRatio
  rw [prod_div_distrib]
  apply (div_eq_div_iff (show (∏ q∈Y,((q:ℚ)+1))≠0 from
    (prod_pos (fun _ _ => by positivity)).ne') (by positivity)).mpr
  rw [mul_comm]
  exact cast.symm

#print axioms clt_floor
#print axioms clt_ratio_le
#print axioms clt_price

end FiveSeedForest
