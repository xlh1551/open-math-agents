import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,723,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨0,37,0,0⟩,
  ⟨0,61,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,2529,0,0⟩,
  ⟨3,2589,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,21,0,0⟩,
  ⟨0,29,0,0⟩,
  ⟨3,2829,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+36)+19)=true := by decide +kernel

theorem block36 (k : ℕ) (lo : 36≤k) (hi : k<48) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-36)
  have ck := ok ⟨k-36,by omega⟩
  change (row (k-36)).valid (120*((k-36)+36)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block36
end EvenFiveSource
