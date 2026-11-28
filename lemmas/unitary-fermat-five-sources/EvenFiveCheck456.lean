import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,19,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨7,9163,3,3⟩,
  ⟨0,11,0,0⟩,
  ⟨3,27609,0,0⟩,
  ⟨3,27669,0,0⟩,
  ⟨0,31,0,0⟩,
  ⟨3,27789,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,27909,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,61,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+456)+19)=true := by decide +kernel

theorem block456 (k : ℕ) (lo : 456≤k) (hi : k<468) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-456)
  have ck := ok ⟨k-456,by omega⟩
  change (row (k-456)).valid (120*((k-456)+456)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block456
end EvenFiveSource
