import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,47,0,0⟩,
  ⟨3,18789,0,0⟩,
  ⟨61,6283,2,60⟩,
  ⟨0,59,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,73,0,0⟩,
  ⟨3,19149,0,0⟩,
  ⟨0,103,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,67,0,0⟩,
  ⟨0,13,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+312)+19)=true := by decide +kernel

theorem block312 (k : ℕ) (lo : 312≤k) (hi : k<324) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-312)
  have ck := ok ⟨k-312,by omega⟩
  change (row (k-312)).valid (120*((k-312)+312)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block312
end EvenFiveSource
