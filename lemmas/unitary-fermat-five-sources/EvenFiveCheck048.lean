import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,2889,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,3189,0,0⟩,
  ⟨0,67,0,0⟩,
  ⟨3,3309,0,0⟩,
  ⟨0,23,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,31,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+48)+19)=true := by decide +kernel

theorem block48 (k : ℕ) (lo : 48≤k) (hi : k<60) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-48)
  have ck := ok ⟨k-48,by omega⟩
  change (row (k-48)).valid (120*((k-48)+48)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block48
end EvenFiveSource
