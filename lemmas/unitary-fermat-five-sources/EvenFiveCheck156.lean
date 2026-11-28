import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,7,0,0⟩,
  ⟨3,9429,0,0⟩,
  ⟨3,9489,0,0⟩,
  ⟨0,71,0,0⟩,
  ⟨3,9609,0,0⟩,
  ⟨0,83,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨7,3283,3,3⟩,
  ⟨367,367,3,183⟩,
  ⟨0,127,0,0⟩,
  ⟨0,13,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+156)+19)=true := by decide +kernel

theorem block156 (k : ℕ) (lo : 156≤k) (hi : k<168) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-156)
  have ck := ok ⟨k-156,by omega⟩
  change (row (k-156)).valid (120*((k-156)+156)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block156
end EvenFiveSource
