import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 7, .factor 3, .factor 103,
  .factor 3, .factor 127, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 439,
  .factor 3, .factor 7, .factor 3, .factor 73,
  .factor 3, .factor 433, .factor 3, .factor 7,
  .factor 3, .factor 23, .factor 3, .factor 26407,
  .factor 3, .factor 7, .factor 3, .factor 113,
  .factor 3, .fermat, .factor 3, .factor 7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (769+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_769 {a : ℕ} (lo : 769≤a) (hi : a≤800) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-769) (List.mem_range.mpr (by omega))
  rw [show 769+(a-769)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
