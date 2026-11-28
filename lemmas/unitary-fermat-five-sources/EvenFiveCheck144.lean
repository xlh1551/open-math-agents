import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,8649,0,0⟩,
  ⟨2903,2903,0,0⟩,
  ⟨3,111,0,0⟩,
  ⟨3,981,0,0⟩,
  ⟨0,23,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,37,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨1021,1021,2,340⟩,
  ⟨0,13,0,0⟩,
  ⟨0,43,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+144)+19)=true := by decide +kernel

theorem block144 (k : ℕ) (lo : 144≤k) (hi : k<156) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-144)
  have ck := ok ⟨k-144,by omega⟩
  change (row (k-144)).valid (120*((k-144)+144)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block144
end EvenFiveSource
