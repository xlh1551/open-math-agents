import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .factor 47, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .factor 89,
  .factor 3, .factor 23, .factor 3, .factor 7,
  .factor 3, .oddPeriod 4, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 86263, .factor 3, .factor 881]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (161+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_161 {a : ℕ} (lo : 161≤a) (hi : a≤192) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-161) (List.mem_range.mpr (by omega))
  rw [show 161+(a-161)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
