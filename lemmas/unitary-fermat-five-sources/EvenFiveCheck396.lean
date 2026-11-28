import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,137,0,0⟩,
  ⟨3,23829,0,0⟩,
  ⟨7963,7963,2,2654⟩,
  ⟨0,19,0,0⟩,
  ⟨0,31,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,24129,0,0⟩,
  ⟨0,101,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,24309,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨3,24429,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+396)+19)=true := by decide +kernel

theorem block396 (k : ℕ) (lo : 396≤k) (hi : k<408) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-396)
  have ck := ok ⟨k-396,by omega⟩
  change (row (k-396)).valid (120*((k-396)+396)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block396
end EvenFiveSource
