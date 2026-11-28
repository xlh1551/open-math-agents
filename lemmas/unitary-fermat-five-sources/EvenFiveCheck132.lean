import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,7929,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,8169,0,0⟩,
  ⟨0,109,0,0⟩,
  ⟨0,59,0,0⟩,
  ⟨11,2783,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,41,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+132)+19)=true := by decide +kernel

theorem block132 (k : ℕ) (lo : 132≤k) (hi : k<144) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-132)
  have ck := ok ⟨k-132,by omega⟩
  change (row (k-132)).valid (120*((k-132)+132)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block132
end EvenFiveSource
