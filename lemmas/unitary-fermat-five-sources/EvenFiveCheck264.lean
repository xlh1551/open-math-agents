import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,15849,0,0⟩,
  ⟨0,47,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨3,16029,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨7,5383,3,3⟩,
  ⟨0,17,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,5463,0,0⟩,
  ⟨0,167,0,0⟩,
  ⟨0,7,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+264)+19)=true := by decide +kernel

theorem block264 (k : ℕ) (lo : 264≤k) (hi : k<276) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-264)
  have ck := ok ⟨k-264,by omega⟩
  change (row (k-264)).valid (120*((k-264)+264)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block264
end EvenFiveSource
