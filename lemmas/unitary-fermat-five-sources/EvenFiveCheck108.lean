import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,6489,0,0⟩,
  ⟨3,177,0,0⟩,
  ⟨2203,2203,2,734⟩,
  ⟨3,6669,0,0⟩,
  ⟨0,43,0,0⟩,
  ⟨0,37,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,53,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,79,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+108)+19)=true := by decide +kernel

theorem block108 (k : ℕ) (lo : 108≤k) (hi : k<120) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-108)
  have ck := ok ⟨k-108,by omega⟩
  change (row (k-108)).valid (120*((k-108)+108)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block108
end EvenFiveSource
