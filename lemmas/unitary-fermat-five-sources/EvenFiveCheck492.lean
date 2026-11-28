import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,7,0,0⟩,
  ⟨0,23,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨3,29709,0,0⟩,
  ⟨3,29769,0,0⟩,
  ⟨61,9943,2,60⟩,
  ⟨3,9963,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,47,0,0⟩,
  ⟨13,3341,2,12⟩,
  ⟨11,10043,0,0⟩,
  ⟨0,11,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+492)+19)=true := by decide +kernel

theorem block492 (k : ℕ) (lo : 492≤k) (hi : k<504) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-492)
  have ck := ok ⟨k-492,by omega⟩
  change (row (k-492)).valid (120*((k-492)+492)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block492
end EvenFiveSource
