import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,151,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,17409,0,0⟩,
  ⟨3,17469,0,0⟩,
  ⟨5843,5843,0,0⟩,
  ⟨0,127,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,17709,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,37,0,0⟩,
  ⟨3,17949,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+288)+19)=true := by decide +kernel

theorem block288 (k : ℕ) (lo : 288≤k) (hi : k<300) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-288)
  have ck := ok ⟨k-288,by omega⟩
  change (row (k-288)).valid (120*((k-288)+288)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block288
end EvenFiveSource
