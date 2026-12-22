import PetuniaChoose

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pet_index (h : C=0 ∨ C=petC k) :
    (C=16 → k%4=1) ∧ (C=64 → k%4=3) := by
  rcases h with rfl|rfl
  · simp
  unfold petC
  have := Nat.mod_lt k (by decide : 0<4)
  interval_cases k%4 <;> decide

theorem pet_top (kp : 2≤k) (eq : k+1=t) (odd : Odd t) (eight : A%8=7)
    (safe : t≠3 ∨ ¬Odd z) : A*(2^k*z^2+2^(t-k)*A^2)%16=14 := by
  have ot := Nat.odd_iff.mp odd
  have low : 16∣2^k*z^2 := by
    by_cases high : 4≤k
    · exact dvd_mul_of_dvd_left (pow_dvd_pow 2 high) _
    have ze : 2∣z := by
      have no := safe.resolve_left (by omega)
      rw [Nat.odd_iff] at no
      omega
    rw [show k=2 by omega]
    exact Nat.mul_dvd_mul (by decide : 4∣4) (pow_dvd_pow_of_dvd ze 2)
  have sq := oxal_sq (Nat.odd_iff.mpr (by omega : A%2=1))
  have va : 2^k*z^2%16=0 := Nat.mod_eq_zero_of_dvd low
  have op : A%16=7 ∨ A%16=15 := by omega
  rw [show t-k=1 by omega,pow_one,Nat.mul_mod]
  rcases op with op|op <;> rw [op] <;> omega

theorem pet_middle (kp : 2≤k) (kt : k+1<t) (odd : Odd t)
    (ek : k%4=1) (eight : A%8=7) : A*(2^k*z^2+2^(t-k)*A^2)%16∈[0,12] := by
  have ot := Nat.odd_iff.mp odd
  have low : 16∣2^k*z^2 := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 4≤k by omega)) _
  have op : A%16=7 ∨ A%16=15 := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rw [Nat.mul_mod]
  by_cases near : t-k=2
  · have sq := oxal_sq (Nat.odd_iff.mpr (by omega : A%2=1))
    rw [near,show (2:ℕ)^2=4 by decide]
    rcases op with op|op <;> rw [op] <;> omega
  have far : 16∣2^(t-k)*A^2 := dvd_mul_of_dvd_left
    (pow_dvd_pow 2 (show 4≤t-k by omega)) _
  rcases op with op|op <;> rw [op] <;> omega

#print axioms pet_index
#print axioms pet_top
#print axioms pet_middle

end FiveSeedForest
