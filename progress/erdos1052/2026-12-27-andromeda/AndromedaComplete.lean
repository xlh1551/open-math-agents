import AndromedaMean

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

noncomputable def andmSet (M r : ℕ) : Finset ℕ :=
  (Icc 8192 (2^(2*r))).filter fun p => Nat.Prime p ∧ ¬p∣M

theorem andm_mem {p M r : ℕ} :
    p∈andmSet M r ↔ (Nat.Prime p ∧ 8192≤p ∧ p≤2^(2*r)) ∧ ¬p∣M := by
  rw [andmSet,mem_filter,mem_Icc]
  tauto

theorem andm_total {M r : ℕ} (large : 1024 ≤ Nat.log 2 r) :
    (∑ p∈andmSet M r,angRate p) ≤ 47*(Nat.log 2 r:ℚ)/64 :=
  andm_mean _ (fun _ hp => (andm_mem.mp hp).1) large

#print axioms andm_mem
#print axioms andm_total

end FiveSeedForest
