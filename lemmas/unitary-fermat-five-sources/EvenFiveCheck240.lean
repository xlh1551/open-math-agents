import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,7,0,0⟩,
  ⟨0,43,0,0⟩,
  ⟨3,14529,0,0⟩,
  ⟨1621,1621,2,1620⟩,
  ⟨0,83,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,109,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,97,0,0⟩,
  ⟨0,29,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,15069,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+240)+19)=true := by decide +kernel

theorem block240 (k : ℕ) (lo : 240≤k) (hi : k<252) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-240)
  have ck := ok ⟨k-240,by omega⟩
  change (row (k-240)).valid (120*((k-240)+240)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block240
end EvenFiveSource
