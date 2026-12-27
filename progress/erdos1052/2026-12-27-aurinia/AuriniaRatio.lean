import AuriniaHeads

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p r z w d k b : ℕ} {S T A : Finset ℕ}

theorem aur_ratio (st : AurState T r w d b A k) :
    arnRatio (aubSmall T b)*(2^k*(w:ℚ))=(2:ℚ)^d*↑(∏ q∈A,q) := by
  let D := aubSmall T b
  have ratio : arnRatio D=((∏ q∈D,q : ℕ):ℚ)/(shiftProduct D:ℚ) := by
    unfold arnRatio
    rw [prod_div_distrib]
    change _=((∏ q∈D,q : ℕ):ℚ)/((∏ q∈D,(q+1) : ℕ):ℚ)
    push_cast
    rfl
  have pos : 0<shiftProduct D := prod_pos fun _ _ => Nat.succ_pos _
  have nz : (shiftProduct D:ℚ)≠0 := by exact_mod_cast pos.ne'
  have eq : 2^k*w*(∏ q∈D,q)=2^d*(∏ q∈A,q)*shiftProduct D := st.eq
  have cast := congrArg (Nat.cast : ℕ→ℚ) eq
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at cast
  change arnRatio D*_ = _
  rw [ratio,mul_comm,mul_div_assoc',div_eq_iff nz]
  exact cast

theorem aur_scale (C : AurContext p S T r z w d) (st : AurState T r w d b A k) :
    let N := 3*z*(∏ q∈A,q)
    let W := T \ aubSmall T b
    (2:ℚ)^k<(N:ℚ)*arnRatio W ∧ (N:ℚ)*arnRatio W≤(1+1/(2:ℚ)^31)*2^k := by
  intro N W
  have ratio := aur_ratio st
  have id : arnRatio T*(3*(aubOdd S T:ℚ))*2^k=(2:ℚ)^d*((N:ℚ)*arnRatio W) := by
    rw [ast_piece (aub_small T b),C.price,Nat.cast_mul]
    unfold N W
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    linear_combination (3*(z:ℚ)*arnRatio (T \ aubSmall T b))*ratio
  have pos : 0<aubOdd S T := lt_of_lt_of_le (by positivity) (aub_range C.cand).1
  obtain ⟨_,_,low,hi⟩ := aub_scale C.cand d C.split
  rw [div_lt_iff₀ (by positivity)] at low
  rw [le_div_iff₀ (by positivity)] at hi
  have a := mul_lt_mul_of_pos_right low (show (0:ℚ)<2^k by positivity)
  have c := mul_le_mul_of_nonneg_right hi (show (0:ℚ)≤2^k by positivity)
  rw [id] at a c
  refine ⟨lt_of_mul_lt_mul_left a (by positivity),?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<2^d by positivity)
  exact c.trans_eq (by ring)

theorem aur_ceil (C : AurContext p S T r z w d) (st : AurState T r w d b A k) :
    2^k<3*z*(∏ q∈A,q) := by
  let N := 3*z*(∏ q∈A,q)
  have h : (2:ℚ)^k<N := (aur_scale C st).1.trans_le
    (mul_le_of_le_one_right (by positivity : (0:ℚ)≤N) (arn_upper _))
  exact_mod_cast h

#print axioms aur_ratio
#print axioms aur_scale
#print axioms aur_ceil

end FiveSeedForest
