import ResedaReverse

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Q : ℕ}

theorem rd_weight (weight : MuWeight P Q q k g) (strong : 4*2^u<q^2)
    (kg : 2*k=u+g) (gp : 3≤g) : P^2≤2^(g-2)*Q^2 := by
  rcases weight with wt|⟨rfl,eq⟩
  · have control := Nat.pow_le_pow_left wt 2
    have scale : (2^k)^2=4*2^u*2^(g-2) := by
      rw [←pow_mul,mul_comm k 2,kg,show (4:ℕ)=2^2 by decide,←pow_add,←pow_add]
      congr 1
      omega
    rw [mul_pow,mul_pow,scale] at control
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<4*2^u)
    nlinarith only [control,Nat.mul_le_mul_left (P^2) strong.le]
  have low : 8≤2^g := Nat.pow_le_pow_right (by decide : 0<2) gp
  have hi : 2≤2^(g-2) :=
    Nat.pow_le_pow_right (by decide : 0<2) (show 1≤g-2 by omega)
  have s : 7≤Q := by omega
  rw [←eq]
  nlinarith only [Nat.mul_le_mul_right (Q^2) hi,Nat.mul_le_mul_right Q s,s]

theorem rd_saved (bound : P^2≤2^(g-2)*Q^2) (qp : 0<Q) (gp : 3≤g)
    (saving : 2^r*Q^(n-1)≤P^(n-1)) : 2*(n+1)+2*r≤(n+1)*g := by
  have h : 2*r≤(g-2)*(n-1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(Q^2)^(n-1))
    calc
      _ = (2^r*Q^(n-1))^2 := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm r 2,mul_comm 2 (n-1)]
      _ ≤ (P^(n-1))^2 := Nat.pow_le_pow_left saving 2
      _ = (P^2)^(n-1) := by rw [←pow_mul,←pow_mul,mul_comm 2 (n-1)]
      _ ≤ (2^(g-2)*Q^2)^(n-1) := Nat.pow_le_pow_left bound _
      _ = _ := by rw [mul_pow,←pow_mul]
  have h₁ := Nat.mul_le_mul_left (g-2) (show n-1≤n+1 by omega)
  have h₂ := congrArg (· *(n+1)) (Nat.sub_add_cancel (show 2≤g by omega))
  nlinarith only [h,h₁,h₂]

#print axioms rd_weight
#print axioms rd_saved

end FiveSeedForest
