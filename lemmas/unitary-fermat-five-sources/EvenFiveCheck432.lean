import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,8643,0,0⟩,
  ⟨0,59,0,0⟩,
  ⟨0,53,0,0⟩,
  ⟨0,79,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨3,26289,0,0⟩,
  ⟨0,151,0,0⟩,
  ⟨0,13,0,0⟩,
  ⟨0,167,0,0⟩,
  ⟨0,97,0,0⟩,
  ⟨0,7,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+432)+19)=true := by decide +kernel

theorem block432 (k : ℕ) (lo : 432≤k) (hi : k<444) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-432)
  have ck := ok ⟨k-432,by omega⟩
  change (row (k-432)).valid (120*((k-432)+432)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block432
end EvenFiveSource
