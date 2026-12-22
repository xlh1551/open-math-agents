import PetuniaSmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pet_order (low : 4∣D) (tp : 3≤t) :
    ∃ k z, 2≤k ∧ k<t ∧ D=2^k*z ∧ (Odd z ∨ k+1=t) := by
  by_cases late : 2^(t-1)∣D
  · obtain ⟨z,eq⟩ := late
    exact ⟨t-1,z,by omega,by omega,eq,Or.inr (by omega)⟩
  have dp : D≠0 := by intro h;apply late;rw [h];exact dvd_zero _
  obtain ⟨k,z,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd dp
  have le : 2≤k := by
    by_contra! h
    rw [eq] at low
    have := Nat.odd_iff.mp odd
    interval_cases k <;> norm_num at low <;> omega
  have hi : k<t := by
    by_contra! h
    apply late
    rw [eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  exact ⟨k,z,le,hi,eq,Or.inl odd⟩

def petC (k : ℕ) : ℕ := 16*2^((5-k%4)%4)

theorem pet_mod (kp : 2≤k) (h : C=0 ∨ C=petC k) : OxalMod C (2^k) := by
  refine ⟨by positivity,dvd_pow_self _ (by omega),
    (by decide : Nat.Coprime 15 2).pow_right _,?_,?_⟩
  · rcases h with rfl|rfl
    · decide
    have := Nat.mod_lt k (by decide : 0<4)
    unfold petC
    interval_cases k%4 <;> decide
  intro pos
  rw [h.resolve_left pos,Nat.ModEq,Nat.mul_mod,nerine_cycle]
  have := Nat.mod_lt k (by decide : 0<4)
  unfold petC
  interval_cases k%4 <;> decide

theorem pet_choose (odd : Odd a) (tp : 3≤t) :
    ∃ k z C, 2≤k ∧ k<t ∧ (Odd z ∨ k+1=t) ∧
      ((C=0 ∧ a=1+2^k*z) ∨ (C=petC k ∧ a+1=2^k*z)) := by
  have := Nat.odd_iff.mp odd
  by_cases pos : a%4=1
  · obtain ⟨k,z,kp,kt,eq,h⟩ := pet_order (D:=a-1) (by omega) tp
    exact ⟨k,z,0,kp,kt,h,Or.inl ⟨rfl,by omega⟩⟩
  obtain ⟨k,z,kp,kt,eq,h⟩ := pet_order (D:=a+1) (by omega) tp
  exact ⟨k,z,petC k,kp,kt,h,Or.inr ⟨rfl,eq⟩⟩

#print axioms pet_order
#print axioms pet_mod
#print axioms pet_choose

end FiveSeedForest
