import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .factor 197089, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 113,
  .factor 3, .factor 7, .factor 3, .factor 257,
  .factor 3, .factor 127, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .factor 43711,
  .factor 3, .factor 7, .factor 3, .factor 89,
  .factor 3, .factor 23, .factor 3, .factor 7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (673+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_673 {a : ℕ} (lo : 673≤a) (hi : a≤704) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-673) (List.mem_range.mpr (by omega))
  rw [show 673+(a-673)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
