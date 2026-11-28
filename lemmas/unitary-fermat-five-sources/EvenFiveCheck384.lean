import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,23049,0,0⟩,
  ⟨7703,7703,0,0⟩,
  ⟨0,149,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨3,23409,0,0⟩,
  ⟨0,73,0,0⟩,
  ⟨3,23529,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,23709,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+384)+19)=true := by decide +kernel

theorem block384 (k : ℕ) (lo : 384≤k) (hi : k<396) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-384)
  have ck := ok ⟨k-384,by omega⟩
  change (row (k-384)).valid (120*((k-384)+384)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block384
end EvenFiveSource
