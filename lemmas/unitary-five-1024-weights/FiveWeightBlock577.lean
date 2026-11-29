import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 7, .factor 3, .factor 47,
  .factor 3, .factor 395407, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 27809,
  .factor 3, .factor 7, .factor 3, .factor 23,
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .factor 66569, .factor 3, .factor 1777,
  .factor 3, .factor 7, .factor 3, .factor 4391,
  .factor 3, .factor 127, .factor 3, .factor 7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (577+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_577 {a : ℕ} (lo : 577≤a) (hi : a≤608) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-577) (List.mem_range.mpr (by omega))
  rw [show 577+(a-577)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
