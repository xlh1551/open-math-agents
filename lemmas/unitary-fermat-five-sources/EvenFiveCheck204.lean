import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,12249,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,12429,0,0⟩,
  ⟨3,12489,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨3,12609,0,0⟩,
  ⟨41,4223,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,12789,0,0⟩,
  ⟨0,31,0,0⟩,
  ⟨3,993,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+204)+19)=true := by decide +kernel

theorem block204 (k : ℕ) (lo : 204≤k) (hi : k<216) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-204)
  have ck := ok ⟨k-204,by omega⟩
  change (row (k-204)).valid (120*((k-204)+204)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block204
end EvenFiveSource
