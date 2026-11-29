import FiveLeafProduct

namespace FiveLeafProduct

def smallLeaves : Finset ℕ := {3, 7, 19, 31, 79, 127, 199, 499, 1249, 1279, 1999, 4999, 5119, 8191, 12799, 20479, 49999, 51199, 79999, 81919, 199999, 799999}

private def divisors : List ℕ := [
  0, 2, 2, 2, 2, 2,
  0, 3, 7, 3, 0, 3,
  0, 0, 3, 0, 3, 29,
  0, 3, 0, 3, 0, 3,
  3, 0, 3, 0, 3, 0,
  0, 3, 17, 3, 7, 3,
  3, 11, 3, 19, 3, 0,
  0, 3, 7, 3, 0, 3,
  3, 0, 3, 11, 3, 0,
  7, 3, 0, 3, 23, 3,
  3, 0, 3, 31, 3, 11,
  23, 3, 0, 3, 7, 3,
  3, 0, 3, 79, 3, 2411,
  0, 3, 7, 3, 719, 3,
  3, 0, 3, 839, 3, 3251]

private def entry (t a : ℕ) : Bool :=
  let q := 2^t*5^a-1
  let d := divisors[t*6+a]?.getD 0
  decide (q∈smallLeaves ∨ q≤1 ∨ (2≤d ∧ d<q ∧ d∣q))
  
set_option maxRecDepth 4096 in
private theorem smallTable : (List.range 15).all (fun t =>
    t==0 || (List.range 6).all (entry t))=true := by decide +kernel

theorem leaf_in_table {q t a : ℕ} (pp : q.Prime) (pos : 0<t) (lo : t≤14)
    (hi : a<6) (val : q+1=2^t*5^a) : q∈smallLeaves := by
  have row := List.all_eq_true.mp smallTable t (List.mem_range.mpr (by omega))
  have nonzero : (t==0)=false := by simp [Nat.ne_of_gt pos]
  simp only [nonzero,Bool.false_or] at row
  have cell := List.all_eq_true.mp row a (List.mem_range.mpr hi)
  have same : 2^t*5^a-1=q := by omega
  dsimp only [entry] at cell
  rw [same] at cell
  rcases of_decide_eq_true cell with good | tiny | ⟨lb,lt,dv⟩
  · exact good
  · have := pp.two_le;omega
  · exact (Nat.not_prime_of_dvd_of_lt dv lb lt pp).elim

end FiveLeafProduct
