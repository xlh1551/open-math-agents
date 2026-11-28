import TensorSliceBlockReindex
namespace TensorSliceBlock
open CriticalTensor Numeric

abbrev Block (n p b r : ℕ) (hp : p≤n) :=
  Feasible (Fin b) (Fin (b+1)) (Fin r) (owner hp)

theorem add_two_foreign {n p b r : ℕ} (hp : p≤n) (h : Block n p b r hp) :
    Block (n+2) p (b+1) r (by omega) := by
  let e : Fin (n+2) ≃ Fin n ⊕ Bool := finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr finTwoEquiv)
  apply reindex (Equiv.refl _) e (finSuccEquiv b) (finSuccEquiv (b+1)) (Equiv.refl _)
    (fun i => Sum.inl (β:=Bool) (owner hp i)) (owner (show p≤n+2 by omega)) _ (grow (owner hp) h)
  intro i
  have eq : owner (show p≤n+2 by omega) i = Fin.castAdd 2 (owner hp i) := rfl
  simp [eq,e]

theorem add_foreign {n p b r : ℕ} (hp : p≤n) (h : Block n p b r hp) (t : ℕ) :
    Block (n+2*t) p (b+t) r (by omega) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have v := add_two_foreign (n:=n+2*t) (b:=b+t) (r:=r) (by omega : p≤n+2*t) ih
    simpa [Nat.mul_succ,Nat.add_assoc] using v

/-- Partition the new first axis into an old group of n and a group of four.
Only the first coordinates of the old points need to be supported on each
individual group. -/
theorem merge_four {n b r s : ℕ} (h : Block (n+4) n b r (by omega))
    (tile : Block (n+4) 4 b s (by omega)) :
    Block (n+4) (n+4) b (r+s) le_rfl := by
  let flip : Fin (n+4) ≃ Fin (n+4) := finAddFlip.trans (finCongr (Nat.add_comm 4 n))
  have atEnd : Feasible (Fin b) (Fin (b+1)) (Fin s) (Fin.natAdd n : Fin 4 → Fin (n+4)) := by
    apply reindex (Equiv.refl _) flip (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (owner (show 4≤n+4 by omega)) (Fin.natAdd n) _ tile
    intro i
    simp [flip,owner,Fin.ext_iff]
  have both := join (owner (show n≤n+4 by omega)) (Fin.natAdd n) h atEnd
  apply reindex finSumFinEquiv.symm (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    finSumFinEquiv.symm (Sum.elim (owner (show n≤n+4 by omega)) (Fin.natAdd n)) (owner le_rfl) _ both
  intro i
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a <;> simp [owner,Fin.ext_iff]

theorem border_of_block {n b r : ℕ} (h : Block n n b r le_rfl) :
    RectBorder n b (b+1) 2 r n := by
  apply to_rect
  exact h

end TensorSliceBlock
#print axioms TensorSliceBlock.add_foreign
#print axioms TensorSliceBlock.merge_four
#print axioms TensorSliceBlock.border_of_block
