import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,13,0,0⟩,
  ⟨3,10869,0,0⟩,
  ⟨3,10929,0,0⟩,
  ⟨0,31,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,89,0,0⟩,
  ⟨0,37,0,0⟩,
  ⟨0,67,0,0⟩,
  ⟨3,873,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨0,7,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+180)+19)=true := by decide +kernel

theorem block180 (k : ℕ) (lo : 180≤k) (hi : k<192) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-180)
  have ck := ok ⟨k-180,by omega⟩
  change (row (k-180)).valid (120*((k-180)+180)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block180
end EvenFiveSource
