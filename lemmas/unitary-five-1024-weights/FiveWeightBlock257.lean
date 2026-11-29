import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 47, .factor 3, .factor 7,
  .factor 3, .factor 23, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .factor 127, .factor 3, .factor 7,
  .factor 3, .oddPeriod 4, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .factor 73,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 4289, .factor 3, .fermat]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (257+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_257 {a : ℕ} (lo : 257≤a) (hi : a≤288) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-257) (List.mem_range.mpr (by omega))
  rw [show 257+(a-257)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
