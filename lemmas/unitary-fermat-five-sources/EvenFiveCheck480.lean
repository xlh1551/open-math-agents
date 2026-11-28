import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,157,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,28929,0,0⟩,
  ⟨0,37,0,0⟩,
  ⟨23,9683,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,227,0,0⟩,
  ⟨0,53,0,0⟩,
  ⟨3,29289,0,0⟩,
  ⟨3,29349,0,0⟩,
  ⟨0,131,0,0⟩,
  ⟨0,17,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+480)+19)=true := by decide +kernel

theorem block480 (k : ℕ) (lo : 480≤k) (hi : k<492) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-480)
  have ck := ok ⟨k-480,by omega⟩
  change (row (k-480)).valid (120*((k-480)+480)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block480
end EvenFiveSource
