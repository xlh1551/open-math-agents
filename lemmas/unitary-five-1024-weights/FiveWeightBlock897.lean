import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 857, .factor 3, .factor 23,
  .factor 3, .factor 7, .factor 3, .factor 18257,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .fermat, .factor 3, .factor 919,
  .factor 3, .factor 7, .factor 3, .fermat,
  .factor 3, .fermat, .factor 3, .factor 7,
  .factor 3, .factor 17, .factor 3, .factor 2393,
  .factor 3, .factor 7, .factor 3, .factor 73]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (897+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_897 {a : ℕ} (lo : 897≤a) (hi : a≤928) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-897) (List.mem_range.mpr (by omega))
  rw [show 897+(a-897)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
