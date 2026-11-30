import FivePrice361PreciseAbundance

namespace FiveSeedForest
open FiveNoFive FermatSquarefree Finset
set_option maxHeartbeats 2200000

private theorem dyadic_exact {k d s : ℕ} {X A : ℚ} (alo : 1≤A) (ahi : A<2)
    (lower : (2:ℚ)^s+2<X) (upper : X<2^(s+1))
    (mass : X*(2:ℚ)^k=((2:ℚ)^d+1)*A) :
    ((2:ℚ)^d+1)*A=(2:ℚ)^d*(X/(2:ℚ)^s) := by
  have kpos : (0:ℚ)<2^k := by positivity
  have kmin : (1:ℚ)≤2^k := one_le_pow₀ (by norm_num)
  have dpos : (0:ℚ)<2^d := by positivity
  have hi : d≤k+s := by
    by_contra! too
    have h : (2:ℚ)^(k+(s+1))≤2^d := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at h
    have a := mul_lt_mul_of_pos_right upper kpos
    have cap := le_mul_of_one_le_right (show (0:ℚ)≤(2:ℚ)^d+1 by positivity) alo
    nlinarith only [a,cap,h,mass]
  have lo : k+s≤d := by
    by_contra! too
    have h : (2:ℚ)^(d+1)≤2^(k+s) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ,pow_add] at h
    have a := mul_lt_mul_of_pos_right lower kpos
    have cap := mul_lt_mul_of_pos_left ahi (show (0:ℚ)<(2:ℚ)^d+1 by positivity)
    nlinarith only [a,cap,h,mass,kmin]
  rw [←mass,le_antisymm hi lo,pow_add]
  field_simp

/-- The precise abundance identity for an odd price whose triple lies
strictly between consecutive powers of two, with room for the additive one. -/
theorem prime_exact_price_mass {n d s P : ℕ} {S : Finset ℕ} (F : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (odd : d≠2)
    (price : (∏q∈S,q^charge (blockForest n S d) q)=P)
    (lower : (2:ℚ)^s+2<3*(P:ℚ)) (upper : (3:ℚ)*P<2^(s+1)) :
    ((2:ℚ)^d+1)*abundance (blockForest n S d)=(2:ℚ)^d*(3*P/(2:ℚ)^s) := by
  classical
  let T := blockForest n S d
  have divF : block d∣2^(padicValNat 2 n)+1 := (block_dvd pr.pos).trans (binary_lift F ids)
  have scaled : (payment S T:ℚ)=(block d:ℚ)*abundance T := payment_scaled F divF
  have cap : (payment S T:ℚ)<2*(block d:ℚ) := by
    exact_mod_cast (payment_interval F divF).2.1
  have blockEq : (3:ℚ)*block d=(2:ℚ)^d+1 := by
    exact_mod_cast (prime_block_formula pr odd)
  have blockPos : (0:ℚ)<block d := by
    linarith [show (0:ℚ)≤2^d by positivity]
  rw [scaled,mul_comm (2:ℚ)] at cap
  have ahi := (mul_lt_mul_iff_right₀ blockPos).mp cap
  have alo : 1≤abundance T := one_le_prod (fun r _ => le_add_of_nonneg_right (by positivity))
  have no2 : 2∉S := fun m => ((F.repeated 2).mp m).2.1 rfl
  have pay : payment S T=2^(charge T 2)*P := by
    unfold payment
    rw [prod_insert no2]
    exact congrArg (fun x : ℕ => 2^(charge T 2)*x) price
  have payRat : (payment S T:ℚ)=2^(charge T 2)*P := by exact_mod_cast pay
  have original : (3:ℚ)*P*2^(charge T 2)=((2:ℚ)^d+1)*abundance T := calc
    _ = 3*((2:ℚ)^(charge T 2)*P) := by ring
    _ = (3*(block d:ℚ))*abundance T := by rw [←payRat,scaled]; ring
    _ = _ := by rw [blockEq]
  exact dyadic_exact alo ahi lower upper original

/-- The same identity supplies a two-sided abundance interval at any
dyadic precision up to the prime index. -/
theorem prime_exact_price_interval {n d s P k : ℕ} {S : Finset ℕ} (F : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (odd : d≠2)
    (price : (∏q∈S,q^charge (blockForest n S d) q)=P)
    (lower : (2:ℚ)^s+2<3*(P:ℚ)) (upper : (3:ℚ)*P<2^(s+1)) (prec : k≤d) :
    let C := (3:ℚ)*P/2^s
    let A := abundance (blockForest n S d)
    C*(1-1/(2:ℚ)^k)≤A ∧ A≤C := by
  intro C A
  have mass := prime_exact_price_mass F ids pr odd price lower upper
  let b : ℚ := 2^d
  change (b+1)*A=b*C at mass
  have bp : 0<b := by positivity
  have ap : 0≤A := by
    dsimp [A,abundance]
    exact prod_nonneg (fun _ _ => by positivity)
  have cp : 0≤C := by positivity
  have cap : A≤C := by
    apply (le_of_mul_le_mul_left _ bp)
    nlinarith only [mass,ap]
  refine ⟨?_,cap⟩
  have kp : (0:ℚ)<2^k := by positivity
  have large : (2:ℚ)^k≤b := pow_le_pow_right₀ (by norm_num) prec
  have small : C-A≤C/b := by
    apply (le_div_iff₀ bp).mpr
    nlinarith only [mass,cap]
  have mono := div_le_div_of_nonneg_left cp kp large
  rw [mul_sub,mul_one,mul_one_div]
  linarith only [small,mono]

theorem prime_price1501_interval {n d k : ℕ} {S : Finset ℕ} (F : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (odd : d≠2) (prec : k≤d)
    (price : (∏q∈S,q^charge (blockForest n S d) q)=1501) :
    (4503:ℚ)/4096*(1-1/(2:ℚ)^k)≤abundance (blockForest n S d) ∧
    abundance (blockForest n S d)≤(4503:ℚ)/4096 := by
  have raw := prime_exact_price_interval (s:=12) F ids pr odd price (by norm_num) (by norm_num) prec
  norm_num at raw ⊢
  exact raw

theorem prime_price901_interval {n d k : ℕ} {S : Finset ℕ} (F : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (odd : d≠2) (prec : k≤d)
    (price : (∏q∈S,q^charge (blockForest n S d) q)=901) :
    (2703:ℚ)/2048*(1-1/(2:ℚ)^k)≤abundance (blockForest n S d) ∧
    abundance (blockForest n S d)≤(2703:ℚ)/2048 := by
  have raw := prime_exact_price_interval (s:=11) F ids pr odd price (by norm_num) (by norm_num) prec
  norm_num at raw ⊢
  exact raw

end FiveSeedForest

#print axioms FiveSeedForest.prime_exact_price_mass

#print axioms FiveSeedForest.prime_exact_price_interval
#print axioms FiveSeedForest.prime_price1501_interval
#print axioms FiveSeedForest.prime_price901_interval
