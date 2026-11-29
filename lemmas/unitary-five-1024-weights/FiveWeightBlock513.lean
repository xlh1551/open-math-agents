import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 15959, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 23, .factor 3, .factor 3823,
  .factor 3, .factor 7, .factor 3, .factor 20897,
  .factor 3, .factor 47, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 431,
  .factor 3, .factor 7, .factor 3, .factor 28111]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (513+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_513 {a : ℕ} (lo : 513≤a) (hi : a≤544) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-513) (List.mem_range.mpr (by omega))
  rw [show 513+(a-513)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
