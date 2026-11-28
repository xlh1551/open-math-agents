import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,3609,0,0⟩,
  ⟨0,41,0,0⟩,
  ⟨3,3729,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨1283,1283,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,17,0,0⟩,
  ⟨17,1343,0,0⟩,
  ⟨3,4089,0,0⟩,
  ⟨0,43,0,0⟩,
  ⟨23,1403,0,0⟩,
  ⟨3,4269,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+60)+19)=true := by decide +kernel

theorem block60 (k : ℕ) (lo : 60≤k) (hi : k<72) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-60)
  have ck := ok ⟨k-60,by omega⟩
  change (row (k-60)).valid (120*((k-60)+60)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block60
end EvenFiveSource
