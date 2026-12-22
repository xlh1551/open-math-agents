import MagnoliaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem magnolia_balance (large : 9≤t) (gh : G=2^(2*t^2)) (ht : h=4*t) :
    G*(8*2^(h^2)*15^(2*h))*G<3^(h^2) := by
  let s := 3+8*h+4*t^2
  have room : 2*s≤h^2 := by
    unfold s
    rw [ht]
    nlinarith only [large,Nat.mul_le_mul_left t large]
  have fit : G*(8*2^(h^2)*15^(2*h))*G≤2^(h^2+s) := by
    have le := Nat.pow_le_pow_left (by decide : 15≤(2:ℕ)^4) (2*h)
    apply (Nat.mul_le_mul_right G (Nat.mul_le_mul_left G (Nat.mul_le_mul_left _ le))).trans
    rw [gh,show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
    exact le_of_eq (congrArg (fun n : ℕ => 2^n) (by unfold s;ring))
  apply fit.trans_lt
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul,←pow_mul]
  calc
    _ ≤ 2^(3*h^2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 8^(h^2) := by rw [pow_mul,show (2:ℕ)^3=8 by decide]
    _ < 9^(h^2) := Nat.pow_lt_pow_left (by decide) (by have := (show 0<h by omega);positivity)
    _ = _ := by rw [mul_comm (h^2) 2,pow_mul,show (3:ℕ)^2=9 by decide]

theorem magnolia_growth (large : 9≤t) (size : 64≤M)
    (gh : G=2^(2*t^2)) (ht : h=4*t) (big : 2^(15^h)≤M) :
    ∃E : Finset ℕ,G*E.card<M ∧ MagnoliaWideGap M (M*G) E := by
  have le : G≤M := by rw [gh];exact (magnolia_factor large).trans (ht ▸ big : 2^(15^(4*t))≤M)
  have gp : 0<G := by rw [gh];positivity
  have cap := magnolia_four size (show M*G≤M^2 by rw [sq];exact Nat.mul_le_mul_left M le)
  obtain ⟨E,lim,gap⟩ := magnolia_wide_exceptions (by omega : 7≤M)
    (big.trans (Nat.le_mul_of_pos_right M gp)) cap
  refine ⟨E,?_,gap⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (3^(h^2)))
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left G lim).trans_lt
  rw [mul_comm M G,←mul_assoc,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (magnolia_balance large gh ht) (by omega)

theorem magnolia_superlinear (t M : ℕ) (large : 9≤t) (big : 2^(15^(4*t))≤M) :
    let G := 2^(2*t^2)
    ∃E : Finset ℕ,G*E.card<M ∧ MagnoliaWideGap M (M*G) E := by
  have low : 6≤15^(4*t) := (show 6≤15^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have size : 64≤M := (show 64≤2^6 by decide).trans
    ((Nat.pow_le_pow_right (by decide) low).trans big)
  exact magnolia_growth large size rfl rfl big

#print axioms magnolia_balance
#print axioms magnolia_growth
#print axioms magnolia_superlinear

end FiveSeedForest
