import CassiaBlock5

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem cassia_index (lo : 32769≤h) (hi : h≤131072) (phase : h%60=41 ∨ h%60=53) :
    ∃z<3276, cassiaHeight z=h := by
  rcases phase with left|right
  · refine ⟨2*((h-32801)/60),by omega,?_⟩
    unfold cassiaHeight
    omega
  refine ⟨2*((h-32813)/60)+1,by omega,?_⟩
  unfold cassiaHeight
  omega

theorem cassia_cover (hi : z<3276) : ∃ k p,CassiaTrial (cassiaHeight z) k p := by
  by_cases h0 : z<546
  · exact cassia_span cassia_rows0 (by omega) h0
  by_cases h1 : z<1092
  · exact cassia_span cassia_rows1 (by omega) h1
  by_cases h2 : z<1638
  · exact cassia_span cassia_rows2 (by omega) h2
  by_cases h3 : z<2184
  · exact cassia_span cassia_rows3 (by omega) h3
  by_cases h4 : z<2730
  · exact cassia_span cassia_rows4 (by omega) h4
  exact cassia_span cassia_rows5 (by omega) hi

theorem cassia_table (lo : 32769≤h) (hi : h≤131072) (phase : h%60=41 ∨ h%60=53) :
    ∃ k p,CassiaTrial h k p := by
  obtain ⟨z,hz,rfl⟩ := cassia_index lo hi phase
  exact cassia_cover hz

#print axioms cassia_index
#print axioms cassia_cover
#print axioms cassia_table

end FiveSeedForest
