import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,13,0,0⟩,
  ⟨3,20229,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,20349,0,0⟩,
  ⟨6803,6803,0,0⟩,
  ⟨3,20469,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨6863,6863,0,0⟩,
  ⟨3,20649,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨7,6923,3,3⟩,
  ⟨53,6943,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+336)+19)=true := by decide +kernel

theorem block336 (k : ℕ) (lo : 336≤k) (hi : k<348) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-336)
  have ck := ok ⟨k-336,by omega⟩
  change (row (k-336)).valid (120*((k-336)+336)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block336
end EvenFiveSource
