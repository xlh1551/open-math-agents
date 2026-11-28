import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,7,0,0⟩,
  ⟨3,19509,0,0⟩,
  ⟨3,1779,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,53,0,0⟩,
  ⟨3,19749,0,0⟩,
  ⟨3,19809,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,23,0,0⟩,
  ⟨2221,2221,2,2220⟩,
  ⟨41,6683,0,0⟩,
  ⟨0,37,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+324)+19)=true := by decide +kernel

theorem block324 (k : ℕ) (lo : 324≤k) (hi : k<336) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-324)
  have ck := ok ⟨k-324,by omega⟩
  change (row (k-324)).valid (120*((k-324)+324)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block324
end EvenFiveSource
