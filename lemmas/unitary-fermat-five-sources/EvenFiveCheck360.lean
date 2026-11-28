import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,11,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨3,21789,0,0⟩,
  ⟨0,89,0,0⟩,
  ⟨0,29,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,22029,0,0⟩,
  ⟨3,22089,0,0⟩,
  ⟨0,31,0,0⟩,
  ⟨0,43,0,0⟩,
  ⟨0,11,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+360)+19)=true := by decide +kernel

theorem block360 (k : ℕ) (lo : 360≤k) (hi : k<372) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-360)
  have ck := ok ⟨k-360,by omega⟩
  change (row (k-360)).valid (120*((k-360)+360)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block360
end EvenFiveSource
