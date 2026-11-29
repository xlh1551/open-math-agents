import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 7, .factor 3, .factor 23,
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 617,
  .factor 3, .factor 7, .factor 3, .factor 73,
  .factor 3, .factor 223, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .factor 89,
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .factor 239, .factor 3, .factor 7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (193+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_193 {a : ℕ} (lo : 193≤a) (hi : a≤224) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-193) (List.mem_range.mpr (by omega))
  rw [show 193+(a-193)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
