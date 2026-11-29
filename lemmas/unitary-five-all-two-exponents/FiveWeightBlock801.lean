import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 503, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 15287, .factor 3, .factor 127,
  .factor 3, .factor 7, .factor 3, .factor 617,
  .factor 3, .factor 14321, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 593,
  .factor 3, .factor 7, .factor 3, .factor 89]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (801+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_801 {a : ℕ} (lo : 801≤a) (hi : a≤832) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-801) (List.mem_range.mpr (by omega))
  rw [show 801+(a-801)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
