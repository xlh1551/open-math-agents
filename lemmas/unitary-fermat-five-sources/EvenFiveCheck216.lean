import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,1179,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,47,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,29,0,0⟩,
  ⟨3,13269,0,0⟩,
  ⟨0,53,0,0⟩,
  ⟨0,61,0,0⟩,
  ⟨0,37,0,0⟩,
  ⟨0,41,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,13629,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+216)+19)=true := by decide +kernel

theorem block216 (k : ℕ) (lo : 216≤k) (hi : k<228) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-216)
  have ck := ok ⟨k-216,by omega⟩
  change (row (k-216)).valid (120*((k-216)+216)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block216
end EvenFiveSource
