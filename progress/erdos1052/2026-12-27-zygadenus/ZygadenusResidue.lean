import ZygadenusTest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zyg_minimum (op : Odd P) (hn : 0<n) (hit : P*n+B ≡ A [MOD 8]) :
    (P*(A+8-B%8)+7)%8+1≤n := by
  have reduced : P*n ≡ A+8-B%8 [MOD 8] := by
    unfold Nat.ModEq at *
    omega
  have sqr : P^2 ≡ 1 [MOD 8] := hlsPrior_nerine_eight op
  have eq := (sqr.mul_right n).symm
  rw [one_mul,sq,mul_assoc] at eq
  have mod := (eq.trans (reduced.mul_left P)).add_right 7
  unfold Nat.ModEq at mod
  omega

theorem zyg_attain (op : Odd (g*p)) (A B : ℕ) :
    0<zygBeta g p A B ∧ g∣zygBeta g p A B ∧ p*zygBeta g p A B+B ≡ A [MOD 8] := by
  have gp := (Nat.odd_mul.mp op).1.pos
  refine ⟨gp.trans_le (zyg_beta_ge g p A B),dvd_mul_right _ _,?_⟩
  let v := A+8-B%8
  let P := g*p
  have mul : p*zygBeta g p A B=P*((P*v+7)%8+1) := by
    unfold zygBeta P v
    rw [←mul_assoc,Nat.mul_comm p g]
  rw [mul]
  have md : (P*v+7)%8+1 ≡ P*v [MOD 8] := by unfold Nat.ModEq;omega
  have sqr : P^2 ≡ 1 [MOD 8] := hlsPrior_nerine_eight op
  have eq := sqr.mul_right v
  rw [one_mul,sq,mul_assoc] at eq
  have final : v+B ≡ A [MOD 8] := by unfold v Nat.ModEq;omega
  exact (((md.mul_left P).trans eq).add_right B).trans final

theorem zyg_least (op : Odd (g*p)) (pos : 0<c) (dv : g∣c)
    (hit : p*c+B ≡ A [MOD 8]) : zygBeta g p A B≤c := by
  obtain ⟨n,rfl⟩ := dv
  have hn := Nat.pos_of_mul_pos_left pos
  rw [←mul_assoc,Nat.mul_comm p g] at hit
  exact Nat.mul_le_mul_left g (zyg_minimum op hn hit)

theorem zyg_floor (op : Odd (g*p)) (pos : 0<n) (hit : g*p*n+B ≡ A [MOD 8]) :
    p*zygBeta g p A B≤g*p*n := by
  rw [mul_assoc g p n, mul_left_comm g p n]
  exact Nat.mul_le_mul_left p (Nat.mul_le_mul_left g (zyg_minimum op pos hit))

#print axioms zyg_minimum
#print axioms zyg_attain
#print axioms zyg_least
#print axioms zyg_floor

end FiveSeedForest
