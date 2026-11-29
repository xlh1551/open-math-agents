import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .factor 263,
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .factor 89,
  .factor 3, .factor 7, .factor 3, .factor 79,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 16057, .factor 3, .halfPeriod 3 8]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (65+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_65 {a : ℕ} (lo : 65≤a) (hi : a≤96) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-65) (List.mem_range.mpr (by omega))
  rw [show 65+(a-65)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
