import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,5049,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨3,5229,0,0⟩,
  ⟨0,71,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,31,0,0⟩,
  ⟨1823,1823,0,0⟩,
  ⟨19,1843,2,18⟩,
  ⟨0,7,0,0⟩,
  ⟨3,807,0,0⟩,
  ⟨0,19,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+84)+19)=true := by decide +kernel

theorem block84 (k : ℕ) (lo : 84≤k) (hi : k<96) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-84)
  have ck := ok ⟨k-84,by omega⟩
  change (row (k-84)).valid (120*((k-84)+84)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block84
end EvenFiveSource
