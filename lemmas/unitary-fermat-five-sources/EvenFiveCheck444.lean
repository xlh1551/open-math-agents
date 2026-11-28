import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,26649,0,0⟩,
  ⟨3,26709,0,0⟩,
  ⟨0,37,0,0⟩,
  ⟨0,23,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,26949,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,27069,0,0⟩,
  ⟨0,29,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨31,9083,5,5⟩,
  ⟨0,193,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+444)+19)=true := by decide +kernel

theorem block444 (k : ℕ) (lo : 444≤k) (hi : k<456) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-444)
  have ck := ok ⟨k-444,by omega⟩
  change (row (k-444)).valid (120*((k-444)+444)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block444
end EvenFiveSource
