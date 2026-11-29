import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 127, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .factor 103,
  .factor 3, .factor 142873, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .factor 23,
  .factor 3, .factor 7, .factor 3, .factor 17137,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .factor 49943]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (353+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_353 {a : ℕ} (lo : 353≤a) (hi : a≤384) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-353) (List.mem_range.mpr (by omega))
  rw [show 353+(a-353)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
