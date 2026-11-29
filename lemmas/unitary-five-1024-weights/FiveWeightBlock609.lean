import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 3761, .factor 3, .factor 89,
  .factor 3, .factor 7, .factor 3, .factor 21943,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 349529, .factor 3, .factor 167,
  .factor 3, .factor 7, .factor 3, .factor 1249,
  .factor 3, .factor 383, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 23,
  .factor 3, .factor 7, .factor 3, .factor 73]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (609+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_609 {a : ℕ} (lo : 609≤a) (hi : a≤640) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-609) (List.mem_range.mpr (by omega))
  rw [show 609+(a-609)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
