import ValerianQuadratic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem valerian_uniform (B b : ℕ) :
    ∃ K : ℕ, ∀ A c k r : ℕ, A≤B → c≤B → k≤2^(b+1) → r≤B+b → ValerianLimit A c k r K := by
  choose F hF using valerian_fixed
  obtain ⟨K,hK⟩ := valerian_collect F B b
  refine ⟨K,?_⟩
  intro A c k r am cm km rm e d q w bad pk high shape quad
  have le := hK A c k r am cm km rm
  exact (hF A c k r e d q w bad pk high shape quad).imp
    (fun h => h.trans_le le) (fun h => h.trans_le (Nat.mul_le_mul_right w le))

theorem valerian_growth (large : 4≤a) : a^2≤2^a := by
  induction a,large using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ 2]
    nlinarith

theorem valerian_log (ap : B+1≤a) (cp : 1≤c) (cm : c≤B)
    (amp : 1≤A) (am : A≤B) (form : e+c=A*2^a) :
    2^(a-1)≤e ∧ a≤Nat.log 2 e+1 ∧ Nat.log 2 e≤a+B := by
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show B≤a-1 by omega)
  have big := Nat.lt_two_pow_self (n:=B)
  have both : 2^(a-1)*2=2^a := by rw [←pow_succ,show a-1+1=a by omega]
  have ab := Nat.le_mul_of_pos_left (2^a) amp
  have low : 2^(a-1)≤e := by omega
  have aux := Nat.le_log_of_pow_le (by decide : 1<2) low
  have high : e<2^(a+B) := by
    have := Nat.mul_le_mul_right (2^a) (show A≤2^B by omega)
    rw [pow_add,mul_comm]
    omega
  have pos : 0<2^(a-1) := by positivity
  have := Nat.log_lt_of_lt_pow (by omega : e≠0) high
  omega

#print axioms valerian_uniform
#print axioms valerian_growth
#print axioms valerian_log

end FiveSeedForest
