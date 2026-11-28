import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,181,0,0⟩,
  ⟨0,71,0,0⟩,
  ⟨0,101,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,18369,0,0⟩,
  ⟨0,29,0,0⟩,
  ⟨6163,6163,2,2054⟩,
  ⟨0,23,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,2667,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+300)+19)=true := by decide +kernel

theorem block300 (k : ℕ) (lo : 300≤k) (hi : k<312) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-300)
  have ck := ok ⟨k-300,by omega⟩
  change (row (k-300)).valid (120*((k-300)+300)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block300
end EvenFiveSource
