import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 7, .factor 3, .factor 79,
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 89,
  .factor 3, .factor 7, .factor 3, .factor 81001,
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .factor 270217, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .factor 13697, .factor 3, .factor 7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (865+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_865 {a : ℕ} (lo : 865≤a) (hi : a≤896) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-865) (List.mem_range.mpr (by omega))
  rw [show 865+(a-865)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
