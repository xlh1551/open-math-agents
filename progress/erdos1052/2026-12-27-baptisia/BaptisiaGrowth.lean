import BaptisiaBranch

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p x k m h a t f : ℕ}

theorem bap_square (pb : 31≤p) (split : t=5*f+2) (fb : 13≤f)
    (size : a^2≤p^x) (lift : f≤a^k) : t^2≤p^(x*k+1) := by
  have top : t^2≤31*f^2 := by
    rw [split]
    nlinarith only [fb,Nat.mul_le_mul_right f fb]
  calc
    t^2 ≤ 31*f^2 := top
    _ ≤ p*(a^k)^2 := Nat.mul_le_mul pb (Nat.pow_le_pow_left lift 2)
    _ = p*(a^2)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm k 2]
    _ ≤ p*(p^x)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size k)
    _ = p^(x*k+1) := by rw [←pow_mul,pow_succ']

theorem bap_account (xp : 2≤x) (kp : 1≤k) (room : m+(k+1)≤h)
    (cube : x^3≤8*3^m) (fifth : (x+1)^5≤3^5*4^m) :
    2≤x*k+1 ∧ (x*k+1)^3≤8*3^h ∧ (x*k+1+1)^5≤3^5*4^h := by
  have high := Nat.mul_le_mul xp kp
  refine ⟨by omega,?_,?_⟩
  · calc
      (x*k+1)^3 ≤ (x*(k+1))^3 := Nat.pow_le_pow_left (by rw [mul_add,mul_one];omega) _
      _ = x^3*(k+1)^3 := mul_pow _ _ _
      _ ≤ 8*3^m*3^(k+1) := Nat.mul_le_mul cube (bap_cubic (k+1))
      _ = 8*3^(m+(k+1)) := by rw [mul_assoc,←pow_add]
      _ ≤ 8*3^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) room)
  calc
    (x*k+1+1)^5 = (x*k+2)^5 := rfl
    _ ≤ (x+1)^5*4^(k+1) := bap_grow xp kp
    _ ≤ 3^5*4^m*4^(k+1) := Nat.mul_le_mul_right _ fifth
    _ = 3^5*4^(m+(k+1)) := by rw [mul_assoc,←pow_add]
    _ ≤ 3^5*4^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) room)

#print axioms bap_square
#print axioms bap_account

end FiveSeedForest
