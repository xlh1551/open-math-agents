import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3121,3121,2,156⟩,
  ⟨11,9383,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,28329,0,0⟩,
  ⟨3,28389,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨3,28569,0,0⟩,
  ⟨3,28629,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,13,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+468)+19)=true := by decide +kernel

theorem block468 (k : ℕ) (lo : 468≤k) (hi : k<480) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-468)
  have ck := ok ⟨k-468,by omega⟩
  change (row (k-468)).valid (120*((k-468)+468)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block468
end EvenFiveSource
