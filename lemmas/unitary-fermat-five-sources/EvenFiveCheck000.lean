import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,9,0,0⟩,
  ⟨3,69,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,189,0,0⟩,
  ⟨83,83,0,0⟩,
  ⟨3,309,0,0⟩,
  ⟨3,123,0,0⟩,
  ⟨3,429,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,23,0,0⟩,
  ⟨0,13,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+0)+19)=true := by decide +kernel

theorem block0 (k : ℕ) (lo : 0≤k) (hi : k<12) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-0)
  have ck := ok ⟨k-0,by omega⟩
  change (row (k-0)).valid (120*((k-0)+0)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block0
end EvenFiveSource
