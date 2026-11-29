import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 1831, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .factor 89,
  .factor 3, .factor 7, .factor 3, .factor 311,
  .factor 3, .factor 1999, .factor 3, .factor 7,
  .factor 3, .factor 1201, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .factor 3583,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 53593, .factor 3, .factor 23]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (737+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_737 {a : ℕ} (lo : 737≤a) (hi : a≤768) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-737) (List.mem_range.mpr (by omega))
  rw [show 737+(a-737)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
