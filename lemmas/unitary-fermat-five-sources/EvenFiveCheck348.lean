import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,41,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,21009,0,0⟩,
  ⟨3,21069,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,21189,0,0⟩,
  ⟨3,21249,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,79,0,0⟩,
  ⟨3,7143,0,0⟩,
  ⟨13,7163,2,12⟩,
  ⟨0,7,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+348)+19)=true := by decide +kernel

theorem block348 (k : ℕ) (lo : 348≤k) (hi : k<360) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-348)
  have ck := ok ⟨k-348,by omega⟩
  change (row (k-348)).valid (120*((k-348)+348)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block348
end EvenFiveSource
