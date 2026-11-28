import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,17,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,59,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨3,22569,0,0⟩,
  ⟨19,7543,2,18⟩,
  ⟨0,23,0,0⟩,
  ⟨0,173,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,53,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,22989,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+372)+19)=true := by decide +kernel

theorem block372 (k : ℕ) (lo : 372≤k) (hi : k<384) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-372)
  have ck := ok ⟨k-372,by omega⟩
  change (row (k-372)).valid (120*((k-372)+372)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block372
end EvenFiveSource
