import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,101,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,10143,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨3,30549,0,0⟩,
  ⟨0,29,0,0⟩,
  ⟨3,30669,0,0⟩,
  ⟨0,41,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,11,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 11, (row k.val).valid (120*(k.val+504)+19)=true := by decide +kernel

theorem block504 (k : ℕ) (lo : 504≤k) (hi : k<515) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-504)
  have ck := ok ⟨k-504,by omega⟩
  change (row (k-504)).valid (120*((k-504)+504)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block504
end EvenFiveSource
