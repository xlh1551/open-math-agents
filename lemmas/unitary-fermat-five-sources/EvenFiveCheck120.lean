import EvenFiveCheckData
namespace EvenFiveSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rows : Array SourceCheck := #[
  ⟨3,7209,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,107,0,0⟩,
  ⟨3,2463,0,0⟩,
  ⟨0,47,0,0⟩,
  ⟨0,23,0,0⟩,
  ⟨3,7569,0,0⟩,
  ⟨3,7629,0,0⟩,
  ⟨0,7,0,0⟩,
  ⟨0,11,0,0⟩,
  ⟨137,137,0,0⟩,
  ⟨3,7869,0,0⟩]
private def row (k : ℕ) := rows.getD k ⟨0,0,0,0⟩
private theorem ok : ∀ k : Fin 12, (row k.val).valid (120*(k.val+120)+19)=true := by decide +kernel

theorem block120 (k : ℕ) (lo : 120≤k) (hi : k<132) :
    ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  use row (k-120)
  have ck := ok ⟨k-120,by omega⟩
  change (row (k-120)).valid (120*((k-120)+120)+19)=true at ck
  rwa [Nat.sub_add_cancel lo] at ck

#print axioms block120
end EvenFiveSource
