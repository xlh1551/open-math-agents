import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 8999, .factor 3, .factor 127,
  .factor 3, .factor 7, .factor 3, .factor 31247,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 607, .factor 3, .factor 23,
  .factor 3, .factor 7, .factor 3, .factor 79,
  .factor 3, .factor 9463, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 1327,
  .factor 3, .factor 7, .factor 3, .factor 5119]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (225+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_225 {a : ℕ} (lo : 225≤a) (hi : a≤256) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-225) (List.mem_range.mpr (by omega))
  rw [show 225+(a-225)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
