import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 7, .factor 3, .factor 5689,
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 47,
  .factor 3, .factor 7, .factor 3, .factor 79,
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .factor 7583, .factor 3, .factor 7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (385+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_385 {a : ℕ} (lo : 385≤a) (hi : a≤416) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-385) (List.mem_range.mpr (by omega))
  rw [show 385+(a-385)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
