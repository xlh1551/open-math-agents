import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,11,0,0⟩,
  ⟨0,107,0,0⟩,
  ⟨0,71,0,0⟩,
  ⟨23,1541,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,14049,0,0⟩,
  ⟨4703,4703,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,149,0,0⟩,
  ⟨3,14289,0,0⟩,
  ⟨0,11,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+228)+19)=true := by decide +kernel

theorem block228 (k : ℕ) (lo : 228≤k) (hi : k<240) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-228)
  have ck := ok ⟨k-228,by omega⟩
  change (row (k-228)).valid (120*((k-228)+228)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block228
end EvenFiveSource
