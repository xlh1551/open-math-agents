import FiveShiftSuccessorProduct
import FiveShiftedFourThousand
namespace FiveOrderSeparation
open FiveNoFive FiveSuccessorPool FiveSuccessorTransfer FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem power_covers_cube (j : ℕ) :
    5445*(128*(30+j+1))^3 < ((2:ℕ)^(30+j))^2 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    change 5445*(128*(30+j+1+1))^3 < ((2:ℕ)^((30+j)+1))^2
    rw [pow_succ (2:ℕ) (30+j),mul_pow (2^(30+j)) 2 2]
    have grow : 5445*(128*(30+j+1+1))^3≤4*(5445*(128*(30+j+1))^3) := by
      nlinarith [Nat.zero_le (j^2),Nat.zero_le (j^3)]
    omega

private theorem small_budget (u P : ℕ) (lo : 4000≤u) (sq : P^2≤5*u^3) : 33*P<2^(u/128) := by
  let j:=u/128-30
  have eq : 30+j=u/128 := by dsimp [j];omega
  have cap : u≤128*(30+j+1) := by omega
  have h:=power_covers_cube j
  rw [eq] at h cap
  apply lt_of_pow_lt_pow_left' 2
  calc (33*P)^2 = 1089*P^2 := by ring
       _ ≤ 1089*(5*u^3) := Nat.mul_le_mul_left _ sq
       _ ≤ 5445*(128*(u/128+1))^3 := by
         rw [←Nat.mul_assoc]
         exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 3)
       _ < _ := h

/-- Apart from the index seven, almost the entire binary size of the successor
must be supplied by distinct prime divisors above one billion. -/
theorem exponential_large_product {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n) (pr : (block p).Prime) (ne : p≠7) :
    let u:=(p-2)/5
    2^(5*u-u/128)<∏q∈bigSuccessors p,q := by
  let u:=(p-2)/5
  let P:=∏q∈smallSuccessors p,q
  let L:=∏q∈bigSuccessors p,q
  change 2^(5*u-u/128)<L
  have shape := (prime_shift_profile D pp pa pr).2.1
  change p-2=5*u at shape
  have lo : 4000≤u := by
    rcases prime_or_large_shift D pp pa pr with h|h|h
    · contradiction
    · exact h.2
    · omega
  have upper := small_radical_bound D big h13 pp pa pr
  have weight : (if S={11,17,19,41,79} then 1 else 5)≤5 := by split <;> decide
  have rad:=(Nat.le_of_dvd (by omega : 0<u) (Nat.prod_primeFactors_dvd u))
  have sq : P^2≤5*u^3 := upper.trans (Nat.mul_le_mul weight (Nat.pow_le_pow_left rad 3))
  have budget:=small_budget u P lo sq
  have form:=prime_block_formula pp (by have:=index_one_mod_six D pp pa;omega)
  have exp : 2^p=4*2^(5*u) := by
    conv_lhs => rw [show p=2+5*u by have:=pp.two_le;omega,pow_add]
    rfl
  have split:=successor_product D pp pa pr
  change block p+1=44*P*L at split
  rw [Nat.mul_assoc] at split
  have exactSize : 2^(5*u)+1=33*(P*L) := by omega
  by_contra! le
  have both:=Nat.mul_le_mul budget.le le
  rw [←pow_add,show u/128+(5*u-u/128)=5*u by omega] at both
  rw [Nat.mul_assoc] at both
  omega
end FiveOrderSeparation
#print axioms FiveOrderSeparation.exponential_large_product
