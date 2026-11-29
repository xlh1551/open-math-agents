import FiveWeightSieve

namespace FermatSuccessor

private def entries : List WeightEvidence := [
  .factor 3, .factor 484999, .factor 3, .factor 7,
  .factor 3, .factor 1423, .factor 3, .factor 127,
  .factor 3, .factor 7, .factor 3, .factor 132247,
  .factor 3, .factor 223, .factor 3, .factor 7,
  .factor 3, .factor 23, .factor 3, .factor 136471,
  .factor 3, .factor 7, .factor 3, .factor 245863,
  .factor 3, .factor 17, .factor 3, .factor 7,
  .factor 3, .factor 103, .factor 3, .factor 47]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
private theorem verified : (List.range 32).all
    (fun j => checkWeight (641+j) (entries[j]?.getD .fermat))=true := by decide +kernel

theorem weight_block_641 {a : ℕ} (lo : 641≤a) (hi : a≤672) :
    ∃ cert, checkWeight a cert=true := by
  have ok := List.all_eq_true.mp verified (a-641) (List.mem_range.mpr (by omega))
  rw [show 641+(a-641)=a by omega] at ok
  exact ⟨_,ok⟩

end FermatSuccessor
