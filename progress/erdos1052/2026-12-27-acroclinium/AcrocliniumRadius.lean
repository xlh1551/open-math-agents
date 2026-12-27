import AcrocliniumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def AcrScale (m t C u c : ℕ) : Prop :=
  c=0 ∨ C=2^u ∧ ∃ v : ℕ, 2^v∣elmDistance m t ∧ 2*c+1≤u ∧ c=v+2

def acrR (m t D C H Z : ℕ) : ℕ :=
  m*max (C*D^2) (H*D)+(elmDistance m t/2)*Z*H

def AcrTest (m t k r Z C u c : ℕ) : Prop :=
  let D := 2^k
  let H := 2^((u+1)/2)
  AcrScale m t C u c ∧ (1+2*D*2^m+D^2)*(acrR m t D C H Z)^m < r*(2^c)^m

theorem acr_factor (dp : 1≤D) (hh : H=2^((u+1)/2)) (hc : AcrScale m t C u c) :
    m*H*2^c≤acrR m t D C H Z := by
  rw [mul_assoc]
  unfold acrR
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_left
  rcases hc with rfl|⟨rfl,v,pv,high,cc⟩
  · rw [pow_zero,mul_one]
    exact (Nat.le_mul_of_pos_right H dp).trans (le_max_right _ _)
  have le : H*2^c≤2^u := by
    rw [hh,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (le.trans (Nat.le_mul_of_pos_right _ (show 0 < D^2 by positivity))).trans
    (le_max_left _ _)

theorem acr_limit (ml : 3≤m) (hp : 1≤H) (fl : D^2≤F)
    (lo : m*H*2^c≤R) (hit : F*R^m < r*(2^c)^m) : 4*m*(D^2*H)<r := by
  have mh : 3≤m*H := ml.trans (Nat.le_mul_of_pos_right m hp)
  have sq : 4≤(m*H)^2 := by nlinarith
  have four : 4*m*(D^2*H)≤F*(m*H)^m := by
    calc
      _ = D^2*(4*(m*H)) := by ring
      _ ≤ F*((m*H)^2*(m*H)) := Nat.mul_le_mul fl (Nat.mul_le_mul_right _ sq)
      _ ≤ _ := by rw [←pow_succ];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ml)
  apply Nat.lt_of_mul_lt_mul_right (a:=(2^c)^m)
  apply lt_of_le_of_lt _ hit
  calc
    _ ≤ F*(m*H)^m*(2^c)^m := Nat.mul_le_mul_right _ four
    _ = F*(m*H*2^c)^m := by rw [mul_pow (m*H),mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo m)

#print axioms acr_factor
#print axioms acr_limit

end FiveSeedForest
