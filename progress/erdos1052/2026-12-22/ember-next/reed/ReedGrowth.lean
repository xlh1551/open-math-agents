import QuillPointwise

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem reed_growth (s : ℕ) (le : 16≤s) : 128*(s+3)≤2^s := by
  induction s, le using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ];omega

theorem reed_size (large : 65536≤e) (sep : 146*u<e)
    (scale : 2*m≤u+Nat.log 2 e) (index : e=7*v) :
    7*2^(max u m)≤2^((v+u)/2) ∧
    64*(2^(max u m))^5*2^((v+u)/2)<2^v := by
  have step := Nat.lt_pow_succ_log_self (by decide : 1<2) e
  have log : 16≤Nat.log 2 e := by
    apply Nat.le_of_lt_succ
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (large.trans_lt step : 2^16 < _)
  have growth := (reed_growth _ log).trans (Nat.pow_log_le_self 2 (by omega))
  constructor
  · apply (Nat.mul_le_mul_right _ (show 7≤2^3 by decide)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show (64:ℕ)=2^6 by decide,←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem reed_exponents (index : e=7*v) (odd : Odd e) (ou : u%2=1) :
    (2^((v+u)/2))^2=2^u*2^v ∧
    2^((e+u)/2)=2^((v+u)/2)*(2^v)^3 ∧
    (2^((e+u)/2))^2=2^u*2^e := by
  have := Nat.odd_iff.mp odd
  refine ⟨?_,?_,?_⟩
  · rw [←pow_mul,←pow_add,show (v+u)/2*2=u+v by omega]
  · rw [←pow_mul,←pow_add,show (e+u)/2=(v+u)/2+v*3 by omega]
  rw [←pow_mul,←pow_add,show (e+u)/2*2=u+e by omega]

#print axioms reed_growth
#print axioms reed_size
#print axioms reed_exponents

end FiveSeedForest
