import OxalisHalf

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def oxalList : List ℕ := [0,1,3,7,15,30,31,60,61,63,120,121,123,127]

theorem oxal_table : ∀ z∈List.range 240, z%15∈[0,1,3,7] → z/2%15∈[0,1,3,7] →
    z/4%15∈[0,1,3,7] → z/8%15∈[0,1,3,7] → z/16%15∈[0,1,3,7] → z∈oxalList := by
  decide +kernel

theorem oxal_window (legal : Ivy x) (k : ℕ) : x/2^k%240∈oxalList := by
  have get (i : ℕ) (small : i≤4) : x/2^k%240/2^i%15∈[0,1,3,7] := by
    have h := nerine_prefix legal (k+i)
    rw [pow_add,←Nat.div_div_eq_div_mul] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    have eq : x/2^k%240/2^i%15=x/2^k/2^i%15 := by
      interval_cases i <;> norm_num <;> omega
    rwa [eq]
  refine oxal_table _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) ?_ (get 1 (by decide)) (get 2 (by decide))
    (get 3 (by decide)) (get 4 (by decide))
  simpa only [pow_zero,Nat.div_one] using get 0 (by decide)

structure OxalNode (G P Z : ℕ) : Prop where
  odd : Z%2=1
  unit : Z%15=1
  bits : Z/G%240∈oxalList
  hit : G*16∣Z+P

theorem oxal_node (b : Oxal X A) (odd : Odd A) (kp : 0<k) (room : 2^k*16∣X) :
    ∃ Z, OxalNode (2^k) A Z := by
  obtain ⟨x,legal,dv⟩ := oxal_cut b room
  have two : 2∣x+1+A := (dvd_mul_of_dvd_right (by decide : 2∣16) _).trans dv
  have := Nat.odd_iff.mp odd
  have even : x%2=0 := by omega
  have same : (x+1)/2^k=x/2^k ∨ k=0 := by
    by_cases h : k=0
    · exact Or.inr h
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    left
    rw [pow_succ',←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,show (x+1)/2=x/2 by omega]
  refine ⟨x+1,by omega,by have := nerine_fifteen legal;omega,?_,dv⟩
  rcases same with h|rfl
  · rw [h];exact oxal_window legal k
  omega

#print axioms oxal_table
#print axioms oxal_window
#print axioms oxal_node

end FiveSeedForest
