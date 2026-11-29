import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 47, .factor 3, .fermat,
  .factor 3, .factor 7, .factor 3, .factor 73,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 281, .factor 3, .factor 89,
  .factor 3, .factor 7, .factor 3, .factor 383,
  .factor 3, .factor 2423, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 113,
  .factor 3, .factor 7, .factor 3, .factor 79]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (993+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_993 {a : ℕ} (lo : 993≤a) (hi : a≤1024) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-993) (List.mem_range.mpr (by omega))
  rw [show 993+(a-993)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
