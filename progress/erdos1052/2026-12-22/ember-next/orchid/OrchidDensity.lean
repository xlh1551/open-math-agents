import OrchidPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def orchidExceptions (M : ℕ) : Finset ℕ :=
  (range (M+1)).filter OrchidBad

theorem orchid_mem : p∈orchidExceptions M ↔ p≤M ∧ OrchidBad p := by
  simp only [orchidExceptions,mem_filter,mem_range,Nat.lt_succ_iff]

theorem orchid_sparse (T : Finset ℕ) (bad : ∀p∈T, OrchidBad p)
    (le : ∀p∈T, p≤M) (pos : 0<M) :
    T.card^38≤2^1236*M^31 := by
  let n := 2*(Nat.log 2 M+1)
  obtain ⟨a,b⟩ := orchid_growth pos (show n=2*(Nat.log 2 M+1) from rfl)
  apply (Nat.pow_le_pow_left (orchid_count T bad le) 38).trans
  apply (orchid_power n).trans
  have ap : 2^(n+12)≤4*M^2*2^12 := by rw [pow_add];exact Nat.mul_le_mul_right _ a
  calc
    _ ≤ 2^418*(2^608*M)*(4*M^2*2^12)^15 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ b) (Nat.pow_le_pow_left ap 15)
    _ = _ := by ring

theorem orchid_density (M : ℕ) : (orchidExceptions M).card^38≤2^1236*M^31 := by
  by_cases pos : 0<M
  · exact orchid_sparse _ (fun _ h => (orchid_mem.mp h).2)
      (fun _ h => (orchid_mem.mp h).1) pos
  have empty : orchidExceptions M=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨le,pp,_⟩ := orchid_mem.mp hp
    have := pp.pos
    omega
  rw [empty,card_empty,zero_pow (by decide : 38≠0)]
  exact Nat.zero_le _

#print axioms orchid_mem
#print axioms orchid_sparse
#print axioms orchid_density

end FiveSeedForest
