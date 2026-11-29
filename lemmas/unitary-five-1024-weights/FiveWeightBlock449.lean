import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 9511, .factor 3, .factor 7,
  .factor 3, .factor 42457, .factor 3, .factor 1913,
  .factor 3, .factor 7, .factor 3, .factor 23,
  .factor 3, .factor 63241, .factor 3, .factor 7,
  .factor 3, .factor 103, .factor 3, .factor 4457,
  .factor 3, .factor 7, .factor 3, .factor 233,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 79, .factor 3, .factor 89]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (449+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_449 {a : ℕ} (lo : 449≤a) (hi : a≤480) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-449) (List.mem_range.mpr (by omega))
  rw [show 449+(a-449)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
