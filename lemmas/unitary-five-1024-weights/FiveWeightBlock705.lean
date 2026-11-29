import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .fermat, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .factor 73,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 47, .factor 3, .factor 2113,
  .factor 3, .factor 7, .factor 3, .factor 23,
  .factor 3, .factor 281, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 127,
  .factor 3, .factor 7, .factor 3, .fermat]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (705+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_705 {a : ℕ} (lo : 705≤a) (hi : a≤736) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-705) (List.mem_range.mpr (by omega))
  rw [show 705+(a-705)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
