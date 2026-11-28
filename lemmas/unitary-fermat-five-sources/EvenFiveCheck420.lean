import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,127,0,0⟩,
  ⟨3,25269,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,23,0,0⟩,
  ⟨0,163,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,191,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,41,0,0⟩,
  ⟨0,31,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+420)+19)=true := by decide +kernel

theorem block420 (k : ℕ) (lo : 420≤k) (hi : k<432) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-420)
  have ck := ok ⟨k-420,by omega⟩
  change (row (k-420)).valid (120*((k-420)+420)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block420
end EvenFiveSource
