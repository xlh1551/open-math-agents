import ZiziaObstructions

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem zizia_rows (vu : v+k<u) (vr : v%4=0) (kr : k%4=0) (ou : u%2=1)
    (bg : G=2^u*2^v*2^k) (bj : J=2^u*2^v+2^u+1) (bk : K=2^(u-(v+k))) :
    (G%15=2 ∧ J%15=5 ∧ (K%16=0 ∨ K%16=2)) ∨
    (G%15=8 ∧ J%15=2 ∧ (K%16=0 ∨ K%16=8)) := by
  have vm : 2^v ≡ 1 [MOD 15] := by rw [Nat.ModEq,nerine_cycle,vr];rfl
  have km : 2^k ≡ 1 [MOD 15] := by rw [Nat.ModEq,nerine_cycle,kr];rfl
  have gm : G%15=2^u%15 := by
    rw [bg]
    exact (show 2^u*2^v*2^k ≡ 2^u [MOD 15] from
      by simpa using (vm.mul_left (2^u)).mul km)
  have jm : J%15=(2^u+2^u+1)%15 := by
    rw [bj]
    exact ((show 2^u*2^v ≡ 2^u [MOD 15] by simpa using vm.mul_left (2^u)).add_right _).add_right _
  have ks : 4≤u-(v+k) → K%16=0 := by
    intro le
    rw [bk]
    exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 le)
  rcases (by omega : u%4=1 ∨ u%4=3) with h|h
  · have um : 2^u%15=2 := by rw [nerine_cycle,h];rfl
    left
    refine ⟨by omega,by omega,?_⟩
    by_cases big : 4≤u-(v+k)
    · exact Or.inl (ks big)
    right;rw [bk,show u-(v+k)=1 by omega];rfl
  have um : 2^u%15=8 := by rw [nerine_cycle,h];rfl
  right
  refine ⟨by omega,by omega,?_⟩
  by_cases big : 4≤u-(v+k)
  · exact Or.inl (ks big)
  right;rw [bk,show u-(v+k)=3 by omega];rfl

#print axioms zizia_rows

end FiveSeedForest
