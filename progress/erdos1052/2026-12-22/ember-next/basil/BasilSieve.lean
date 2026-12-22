import BasilTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem basil_cases (hc : BasilCases h) : basilReject h=true := by
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact basil_test17393
  · exact basil_test18461
  · exact basil_test20261
  · exact basil_test22961
  · exact basil_test23741
  · exact basil_test24113
  · exact basil_test24953
  · exact basil_test25841
  · exact basil_test29873
  · exact basil_test31541

theorem basil_index (lo : 16385≤h) (hi : h≤32768) (phase : h%60=41 ∨ h%60=53) :
    ∃z<546, basilHeight z=h := by
  rcases phase with left|right
  · refine ⟨2*((h-16421)/60),by omega,?_⟩
    unfold basilHeight
    omega
  refine ⟨2*((h-16433)/60)+1,by omega,?_⟩
  unfold basilHeight
  omega

theorem basil_sieve (lo : 16385≤h) (hi : h≤32768) (phase : h%60=41 ∨ h%60=53)
    (hp : Nat.Prime h) (m0 : Nat.Prime (2^h-1)) (m1 : Nat.Prime (2*2^h-3))
    (m2 : Nat.Prime (4*2^h-7)) : False := by
  obtain ⟨z,lt,eq⟩ := basil_index lo hi phase
  have row := basil_check basil_rows lt
  unfold BasilRow at row
  rw [eq] at row
  split at row
  · exact basil_reject (by omega) m1 (basil_cases row)
  exact gardenia_trial row (by omega) hp m0 m1 m2

#print axioms basil_cases
#print axioms basil_index
#print axioms basil_sieve

end FiveSeedForest
