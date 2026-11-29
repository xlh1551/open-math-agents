import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .factor 479, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 40639,
  .factor 3, .factor 7, .factor 3, .factor 73,
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .factor 23,
  .factor 3, .factor 7, .factor 3, .factor 480047,
  .factor 3, .factor 1399, .factor 3, .factor 7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (481+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_481 {a : ℕ} (lo : 481≤a) (hi : a≤512) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-481) (List.mem_range.mpr (by omega))
  rw [show 481+(a-481)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
