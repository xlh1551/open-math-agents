import ViscariaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def wlwPossible (s A : ℕ) : Bool :=
  (List.range 7).any fun v =>
    (List.range (s+1)).all fun i => !((v+2^i)%7 == A%2^i%7)

theorem wlw_seven (bad : PoppyBad e d) (s : ℕ) :
    wlwPossible s ((d-1)%2^s)=true := by
  obtain ⟨_,_,big,_⟩ := quill_facts bad
  refine List.any_eq_true.mpr ⟨(d-1)%7,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  have le : i≤s := Nat.le_of_lt_succ (List.mem_range.mp hi)
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le),Bool.not_eq_true']
  apply beq_eq_false_iff_ne.mpr
  intro eq
  have id := Nat.mod_add_div (d-1) (2^i)
  have md : (d-1)%2^i+2^i*((d-1)/2^i+1) ≡ (d-1)%2^i+0 [MOD 7] := by
    rw [Nat.mul_succ,←add_assoc,id,add_zero]
    exact (((Nat.mod_modEq (d-1) 7).add_right (2^i)).symm.trans eq)
  have dv := Nat.add_modEq_left_iff.mp md
  have prime : Nat.Prime 7 := by decide
  exact saffron_avoid bad prime (by decide) (ulmus_small bad (by omega)) i
    ((prime.dvd_mul.mp dv).resolve_left (lav_nopow prime (by decide) i))

#print axioms wlw_seven

end FiveSeedForest
