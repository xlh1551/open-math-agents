import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,7,0,0⟩,
  ⟨0,37,0,0⟩,
  ⟨0,83,0,0⟩,
  ⟨2741,2741,0,0⟩,
  ⟨8243,8243,0,0⟩,
  ⟨0,43,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨7,8323,3,3⟩,
  ⟨0,113,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨0,179,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+408)+19)=true := by decide +kernel

theorem block408 (k : ℕ) (lo : 408≤k) (hi : k<420) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-408)
  have ck := ok ⟨k-408,by omega⟩
  change (row (k-408)).valid (120*((k-408)+408)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block408
end EvenFiveSource
