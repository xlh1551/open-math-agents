import WaterlilyResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem waterlily_table : ∀ i∈List.range 4, ∀ a∈[1,3],
    ¬(2^a*(2^i-1)^2+1 ≡ 2^((a+i)%4) [MOD 15]) ∧
    ¬((2^i-1)^2+2^a ≡ 2^i [MOD 15]) := by
  decide +kernel

theorem waterlily_lower_phase (H : Sweetpea e d j h u g m q) (oh : h%2=1) :
    ¬(q ≡ 2^m [MOD 15]) := by
  obtain ⟨phase,_,_,md⟩ := glad_phase H oh
  have ou := Nat.odd_iff.mp H.odd
  have cu : 2^u ≡ 2^(u%4) [MOD 15] := nerine_cycle u
  have cm : 2^m ≡ 2^((u%4+j%4)%4) [MOD 15] := by
    rw [Nat.ModEq,nerine_cycle m,phase,←Nat.add_mod]
  intro eq
  apply (waterlily_table _ (List.mem_range.mpr (Nat.mod_lt j (by decide : 0<4)))
    (u%4) (by simp;omega)).1
  exact ((cu.symm.mul_right _).add_right _).trans (md.symm.trans (eq.trans cm))

theorem waterlily_upper_phase (H : EustData e d f x j h u t m q) :
    ¬(q ≡ 2^m [MOD 15]) := by
  have phase : m%4=j%4 := by have := H.scale;have := H.oh;omega
  have ou := H.time
  have cu : 2^u ≡ 2^(u%4) [MOD 15] := nerine_cycle u
  have cm : 2^m ≡ 2^(j%4) [MOD 15] := by rw [Nat.ModEq,nerine_cycle m,phase]
  have dm : d ≡ 1 [MOD 15] := by
    have := nerine_fifteen H.legal
    have := H.high.big
    rw [Nat.ModEq]
    omega
  have cut : 2^j-d ≡ 2^(j%4)-1 [MOD 15] := by
    apply Nat.ModEq.add_right_cancel dm
    rw [Nat.sub_add_cancel H.high.below.le,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    exact nerine_cycle j
  have md := (cut.pow 2).add cu
  rw [H.hu,H.high.first] at md
  intro eq
  apply (waterlily_table _ (List.mem_range.mpr (Nat.mod_lt j (by decide : 0<4)))
    (u%4) (by simp;omega)).2
  rw [H.hu]
  have dq := dm.mul_right q
  rw [one_mul] at dq
  exact md.symm.trans (dq.trans (eq.trans cm))

#print axioms waterlily_table
#print axioms waterlily_lower_phase
#print axioms waterlily_upper_phase

end FiveSeedForest
