import LarkspurLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ δ ξ η : ℤ} {f : ℕ → ℤ}

theorem larkspur_cost (lo : 4≤l) : 4*(l+1)*(l-2)≤3*2^l := by
  induction l,lo using Nat.le_induction with
  | base => decide
  | succ l h ih =>
    rw [pow_succ]
    have aux : (l+1+1)*(l+1-2)≤2*((l+1)*(l-2)) := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show 4+a+1-2=a+3 by omega,show 4+a-2=a+2 by omega]
      nlinarith
    nlinarith only [ih,aux]

theorem larkspur_logpow (pp : p.Prime) (hp : 0<m) (rp : 16≤R) (mr : 4*m<R) :
    R^padicValNat p m ≤ 2^((Nat.log 2 R+1)*padicValNat p m) ∧
    4*((Nat.log 2 R+1)*padicValNat p m)≤3*R := by
  let _ : Fact p.Prime := ⟨pp⟩
  have v : p^padicValNat p m∣m := (padicValNat_dvd_iff_le hp.ne').mpr le_rfl
  have t := (Nat.pow_le_pow_left pp.two_le _).trans (Nat.le_of_dvd hp v)
  have ht : 2^(padicValNat p m+2)≤R := by rw [pow_add];omega
  have limit := Nat.le_log_of_pow_le (by decide : 1<2) ht
  constructor
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) R).le _
  rw [←mul_assoc]
  have base : 4≤Nat.log 2 R := Nat.le_log_of_pow_le (by decide) rp
  exact (Nat.mul_le_mul_left _ (by omega : padicValNat p m≤Nat.log 2 R-2)).trans
    ((larkspur_cost base).trans (Nat.mul_le_mul_left 3 (Nat.pow_log_le_self _ (by omega))))

#print axioms larkspur_cost
#print axioms larkspur_logpow

end FiveSeedForest
