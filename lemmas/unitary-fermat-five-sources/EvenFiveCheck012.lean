import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,243,0,0⟩,
  ⟨263,263,0,0⟩,
  ⟨283,283,2,94⟩,
  ⟨0,17,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,29,0,0⟩,
  ⟨3,363,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨0,41,0,0⟩,
  ⟨3,1269,0,0⟩,
  ⟨3,1329,0,0⟩,
  ⟨0,7,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+12)+19)=true := by decide +kernel

theorem block12 (k : ℕ) (lo : 12≤k) (hi : k<24) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-12)
  have ck := ok ⟨k-12,by omega⟩
  change (row (k-12)).valid (120*((k-12)+12)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block12
end EvenFiveSource
