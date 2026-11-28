import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,5043,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,67,0,0⟩,
  ⟨0,59,0,0⟩,
  ⟨3,15429,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,137,0,0⟩,
  ⟨11,5203,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,163,0,0⟩,
  ⟨0,23,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+252)+19)=true := by decide +kernel

theorem block252 (k : ℕ) (lo : 252≤k) (hi : k<264) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-252)
  have ck := ok ⟨k-252,by omega⟩
  change (row (k-252)).valid (120*((k-252)+252)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block252
end EvenFiveSource
