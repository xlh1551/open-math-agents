import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,31,0,0⟩,
  ⟨0,79,0,0⟩,
  ⟨0,29,0,0⟩,
  ⟨0,139,0,0⟩,
  ⟨3,16809,0,0⟩,
  ⟨3,16869,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨0,23,0,0⟩,
  ⟨0,17,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+276)+19)=true := by decide +kernel

theorem block276 (k : ℕ) (lo : 276≤k) (hi : k<288) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-276)
  have ck := ok ⟨k-276,by omega⟩
  change (row (k-276)).valid (120*((k-276)+276)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block276
end EvenFiveSource
