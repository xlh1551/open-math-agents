import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,13,0,0⟩,
  ⟨3,1509,0,0⟩,
  ⟨0,43,0,0⟩,
  ⟨3,543,0,0⟩,
  ⟨0,31,0,0⟩,
  ⟨3,1749,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,267,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,23,0,0⟩,
  ⟨3,2049,0,0⟩,
  ⟨3,2109,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+24)+19)=true := by decide +kernel

theorem block24 (k : ℕ) (lo : 24≤k) (hi : k<36) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-24)
  have ck := ok ⟨k-24,by omega⟩
  change (row (k-24)).valid (120*((k-24)+24)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block24
end EvenFiveSource
