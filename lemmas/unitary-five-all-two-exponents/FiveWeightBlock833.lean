import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 23, .factor 3, .factor 7,
  .factor 3, .factor 92297, .factor 3, .factor 2833,
  .factor 3, .factor 7, .factor 3, .factor 607,
  .factor 3, .factor 3767, .factor 3, .factor 7,
  .factor 3, .factor 24391, .factor 3, .factor 76423,
  .factor 3, .factor 7, .factor 3, .factor 23,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 359, .factor 3, .factor 4513]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (833+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_833 {a : ℕ} (lo : 833≤a) (hi : a≤864) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-833) (List.mem_range.mpr (by omega))
  rw [show 833+(a-833)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
