import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .fermat, .factor 3, .factor 52807,
  .factor 3, .factor 7, .factor 3, .factor 73,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 4463, .factor 3, .factor 223,
  .factor 3, .factor 7, .factor 3, .factor 89,
  .factor 3, .factor 23, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 11471,
  .factor 3, .factor 7, .factor 3, .factor 315743]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (417+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_417 {a : ℕ} (lo : 417≤a) (hi : a≤448) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-417) (List.mem_range.mpr (by omega))
  rw [show 417+(a-417)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
