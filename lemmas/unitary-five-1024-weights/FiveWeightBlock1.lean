import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 7, .factor 3, .seedCollision,
  .factor 3, .seedCollision, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 113,
  .factor 3, .factor 7, .factor 3, .halfPeriod 4 7,
  .factor 3, .factor 127, .factor 3, .factor 7,
  .factor 3, .factor 457, .factor 3, .halfPeriod 4 6,
  .factor 3, .factor 7, .factor 3, .factor 47,
  .factor 3, .oddPeriod 4, .factor 3, .factor 7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (1+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_1 {a : ℕ} (lo : 1≤a) (hi : a≤32) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-1) (List.mem_range.mpr (by omega))
  rw [show 1+(a-1)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
