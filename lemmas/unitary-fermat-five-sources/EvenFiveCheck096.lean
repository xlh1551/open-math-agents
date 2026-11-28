import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,11,0,0⟩,
  ⟨0,89,0,0⟩,
  ⟨3,5889,0,0⟩,
  ⟨0,73,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,61,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨3,6189,0,0⟩,
  ⟨0,29,0,0⟩,
  ⟨3,6309,0,0⟩,
  ⟨3,6369,0,0⟩,
  ⟨0,7,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+96)+19)=true := by decide +kernel

theorem block96 (k : ℕ) (lo : 96≤k) (hi : k<108) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-96)
  have ck := ok ⟨k-96,by omega⟩
  change (row (k-96)).valid (120*((k-96)+96)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block96
end EvenFiveSource
