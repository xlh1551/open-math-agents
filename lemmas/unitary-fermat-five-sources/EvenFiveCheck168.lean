import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨0,17,0,0⟩,
  ⟨0,53,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,19,0,0⟩,
  ⟨0,73,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,10449,0,0⟩,
  ⟨3,10509,0,0⟩,
  ⟨3,10569,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,10689,0,0⟩,
  ⟨3583,3583,3,1791⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+168)+19)=true := by decide +kernel

theorem block168 (k : ℕ) (lo : 168≤k) (hi : k<180) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-168)
  have ck := ok ⟨k-168,by omega⟩
  change (row (k-168)).valid (120*((k-168)+168)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block168
end EvenFiveSource
