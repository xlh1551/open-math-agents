import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 168449, .factor 3, .factor 80929,
  .factor 3, .factor 7, .factor 3, .factor 89,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 977, .factor 3, .factor 39761,
  .factor 3, .factor 7, .factor 3, .factor 2647,
  .factor 3, .oddPeriod 4, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 127,
  .factor 3, .factor 7, .factor 3, .factor 23]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (33+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_33 {a : ℕ} (lo : 33≤a) (hi : a≤64) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-33) (List.mem_range.mpr (by omega))
  rw [show 33+(a-33)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
