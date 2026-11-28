import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,7,0,0⟩,
  ⟨7,1463,3,3⟩,
  ⟨0,11,0,0⟩,
  ⟨0,29,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,47,0,0⟩,
  ⟨0,83,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,4809,0,0⟩,
  ⟨3,1623,0,0⟩,
  ⟨3,4929,0,0⟩,
  ⟨0,17,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+72)+19)=true := by decide +kernel

theorem block72 (k : ℕ) (lo : 72≤k) (hi : k<84) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-72)
  have ck := ok ⟨k-72,by omega⟩
  change (row (k-72)).valid (120*((k-72)+72)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block72
end EvenFiveSource
