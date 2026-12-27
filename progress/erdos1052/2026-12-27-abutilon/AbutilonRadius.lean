import AbutilonNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def AbtScale (m t k C u c : ℕ) : Prop :=
  c=0 ∨ C=2^u ∧ ∃ v : ℕ, 2^v∣m+t ∧ 2*k+3+2*v≤u ∧ c=2*k+2+v

def AbtTest (m t k r Z C u c : ℕ) : Prop :=
  let D := 2^k
  let G := 2^(2*k-2)
  let R := max (m*D^2) (m*D+(m+t)*G*Z)*max C (2^((u+1)/2))
  AbtScale m t k C u c ∧
    ((m≤8*Z^2 ∧ (D^2+2*D*2^m+1)*R^m < r*(2^c)^m) ∨
     (C=2^u ∧ m≤2*k ∧ 2*k+1≤u ∧ D^2*(m*D^2*2^u)^m < r*(2^c)^m))

theorem abt_factor (tt : t+1=2*k) (dd : D=2^k) (hh : H=2^((u+1)/2))
    (hc : AbtScale m t k C u c) : m*H*2^c≤m*D^2*max C H := by
  rw [mul_assoc m H,mul_assoc m (D^2)]
  apply Nat.mul_le_mul_left
  rcases hc with rfl|⟨rfl,v,_,high,rfl⟩
  · rw [pow_zero,mul_one]
    have dp : 0 < D := by rw [dd];positivity
    exact (le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  apply le_trans _ (Nat.mul_le_mul_left (D^2) (le_max_left (2^u) H))
  rw [dd,hh,←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem abt_limit (ml : 3≤m) (hp : 1≤H) (rm : r≤m*p) (fl : 2≤F)
    (lo : m*H*2^c≤R) (hit : F*R^m < r*(2^c)^m) : m<r ∧ 2*H≤p := by
  have rs : 2*(m*H)<r := by
    by_contra! short
    apply hit.not_ge
    calc
      _ ≤ F*(m*H)^m*(2^c)^m := by
        apply Nat.mul_le_mul_right
        exact short.trans (Nat.mul_le_mul fl (Nat.le_self_pow (by omega) _))
      _ = F*(m*H*2^c)^m := by rw [mul_pow (m*H),mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo m)
  have := Nat.le_mul_of_pos_right m hp
  refine ⟨by omega,?_⟩
  rw [mul_left_comm] at rs
  exact (Nat.lt_of_mul_lt_mul_left (rs.trans_le rm)).le

#print axioms abt_factor
#print axioms abt_limit

end FiveSeedForest
