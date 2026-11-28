import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,1281,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,23,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,11769,0,0⟩,
  ⟨0,59,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,11949,0,0⟩,
  ⟨3,12009,0,0⟩,
  ⟨0,101,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨3,12189,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+192)+19)=true := by decide +kernel

theorem block192 (k : ℕ) (lo : 192≤k) (hi : k<204) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-192)
  have ck := ok ⟨k-192,by omega⟩
  change (row (k-192)).valid (120*((k-192)+192)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block192
end EvenFiveSource
