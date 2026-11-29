import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 62423, .factor 3, .factor 7,
  .factor 3, .factor 457, .factor 3, .factor 233,
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .factor 127, .factor 3, .factor 7,
  .factor 3, .factor 79, .factor 3, .factor 47,
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .factor 3343]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (929+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_929 {a : ℕ} (lo : 929≤a) (hi : a≤960) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-929) (List.mem_range.mpr (by omega))
  rw [show 929+(a-929)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
