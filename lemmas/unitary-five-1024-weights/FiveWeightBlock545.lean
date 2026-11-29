import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 2383, .factor 3, .factor 7,
  .factor 3, .factor 1049, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .factor 79,
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .factor 137, .factor 3, .factor 127,
  .factor 3, .factor 7, .factor 3, .factor 73,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .factor 64271]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (545+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_545 {a : ℕ} (lo : 545≤a) (hi : a≤576) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-545) (List.mem_range.mpr (by omega))
  rw [show 545+(a-545)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
