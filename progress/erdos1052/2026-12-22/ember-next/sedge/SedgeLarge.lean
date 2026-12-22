import SedgeSmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_separate (kp : 0<k)
    (huge : H^(9*k)<T) (sm : D^4≤H^(9*k)*T^(4*k-2))
    (low : T^(4*k-1)≤V^4) (high : (2*V)^4≤H^(9*k)*T^(4*k-1)) :
    D<V ∧ V+D<(T+1)^k := by
  have tp : 0<T := by omega
  have step : D<V := by
    by_contra! no
    have h := (low.trans (Nat.pow_le_pow_left no _)).trans sm
    have lt := Nat.mul_lt_mul_of_pos_right huge (show 0<T^(4*k-2) by positivity)
    rw [←pow_succ',show 4*k-2+1=4*k-1 by omega] at lt
    exact lt.not_ge h
  refine ⟨step,?_⟩
  have lt := high.trans_lt (Nat.mul_lt_mul_of_pos_right huge (by positivity))
  rw [←pow_succ',show 4*k-1+1=4*k by omega,mul_comm 4 k,pow_mul] at lt
  have bound : T^k≤(T+1)^k := Nat.pow_le_pow_left (by omega) _
  by_contra! no
  exact lt.not_ge (Nat.pow_le_pow_left (by omega) _)

theorem sedge_compare (kp : 0<k) (tp : 0<T) (big : 16≤H)
    (small : 16*N^4≤H) (rad : R^4≤H*T^2) (ap : 0<A) (mul : A≤H)
    (low : T^(4*k-1)≤X^4) (high : X^4≤H^2*T^(4*k-1))
    (eq : V=A^(2*k-1)*X) (size : D≤H^(2*k)*(N^(k-1)*R*(T+1)^(k-1)))
    (alt : V≤D ∨ (T+1)^k≤V+D) : T≤H^(9*k) := by
  subst V
  by_contra! huge
  have sm := (Nat.pow_le_pow_left size 4).trans (sedge_small tp kp small rad)
  have lo := low.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left X
    (show 0<A^(2*k-1) by positivity)) 4)
  obtain ⟨l,r⟩ := sedge_separate kp huge sm lo (sedge_scaled big kp mul high)
  exact alt.elim l.not_ge r.not_ge

#print axioms sedge_separate
#print axioms sedge_compare

end FiveSeedForest
