import MagnoliaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem magnolia_save (high : 2*(4*A+12)≤h) (width : N≤15^(h+1)) :
    8*2^(h^2)*15^(2*h)*N^A<3^(h^2) := by
  let s := 3+8*h+4*A*(h+1)
  have small : s≤(4*A+12)*h := by
    unfold s
    rw [mul_add,add_mul (4*A) 12 h,mul_one]
    omega
  have room : 2*s≤h^2 := by
    apply (Nat.mul_le_mul_left 2 small).trans
    rw [←mul_assoc,sq]
    exact Nat.mul_le_mul_right _ high
  have fit : 8*15^(2*h)*N^A≤2^s := by
    have a := Nat.pow_le_pow_left (by decide : 15≤(2:ℕ)^4) (2*h)
    have b := Nat.pow_le_pow_left
      (width.trans (Nat.pow_le_pow_left (by decide : 15≤(2:ℕ)^4) (h+1))) A
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 8 a) b).trans
    rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add]
    exact le_of_eq (congrArg (fun n : ℕ => 2^n) (by unfold s;ring))
  rw [show 8*2^(h^2)*15^(2*h)*N^A=2^(h^2)*(8*15^(2*h)*N^A) by ring]
  apply (Nat.mul_le_mul_left _ fit).trans_lt
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [←pow_add,←pow_mul,←pow_mul]
  calc
    _ ≤ 2^(3*h^2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 8^(h^2) := by rw [pow_mul,show (2:ℕ)^3=8 by decide]
    _ < 9^(h^2) := Nat.pow_lt_pow_left (by decide) (by have := (show 0<h by omega);positivity)
    _ = _ := by rw [mul_comm (h^2) 2,pow_mul,show (3:ℕ)^2=9 by decide]

theorem magnolia_ratio (size : 7≤M) (high : 2*(4*A+12)≤h)
    (width : Nat.log 2 M≤15^(h+1)) (bound : 3^(h^2)*N≤8*2^(h^2)*15^(2*h)*M) :
    (Nat.log 2 M)^A*N<M := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (3^(h^2)))
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ bound).trans_lt
  rw [←mul_assoc,mul_comm ((Nat.log 2 M)^A)]
  exact Nat.mul_lt_mul_of_pos_right (magnolia_save high width) (by omega)

theorem magnolia_density (A M : ℕ) (size : 7≤M)
    (high : 2*(4*A+12)≤Nat.log 15 (Nat.log 2 M)) :
    ∃E : Finset ℕ,(Nat.log 2 M)^A*E.card<M ∧ MagnoliaGap M E := by
  let h := Nat.log 15 (Nat.log 2 M)
  have wide : 1≤Nat.log 2 M := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤M)
  have hle : 15^h≤Nat.log 2 M := Nat.pow_log_le_self 15 (by omega)
  have le : 2^(15^h)≤M := (Nat.pow_le_pow_right (by decide : 0<2) hle).trans
    (Nat.pow_log_le_self 2 (by omega))
  have width : Nat.log 2 M≤15^(h+1) := (Nat.lt_pow_succ_log_self (by decide : 1<15) _).le
  obtain ⟨E,cap,gap⟩ := magnolia_exceptions size le
  exact ⟨E,magnolia_ratio size high width cap,gap⟩

#print axioms magnolia_save
#print axioms magnolia_ratio
#print axioms magnolia_density

end FiveSeedForest
