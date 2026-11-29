import FiveNoFiveExclusiveIndices
import FiveResidualComplete

namespace FiveNoFive

private theorem squareIndexPrime : Nat.Prime 22831921784467 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=45)
    (fs:=[(2,1),(3,5),(73,1),(163,1),(1987,2)])
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl <;> norm_num1

/-- The square of the exceptional prime index is never a binary index. -/
theorem index1987_square : BadIndex (1987^2) := by
  apply badIndex (q:=22831921784467) squareIndexPrime (by decide)
    (power_div (fuel:=22) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u:=6287) squareIndexPrime (by decide) (by decide) (by decide) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide

/-- If 1987 occurs, every prime factor of the complementary index is
a different prime at least 1543. -/
theorem exceptional_index_cofactor {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (idx : 1987 ∣ padicValNat 2 n) :
    ∃ k, padicValNat 2 n = 1987*k ∧
      ∀ p, p.Prime → p ∣ k → 1543 ≤ p ∧ p ≠ 1987 := by
  obtain ⟨k,eq⟩ := idx
  refine ⟨k,eq,?_⟩
  intro p pp pk
  have kd : k ∣ padicValNat 2 n := eq ▸ dvd_mul_left _ _
  have idx : 1987 ∣ padicValNat 2 n := eq ▸ dvd_mul_right _ _
  constructor
  · by_contra! small
    have seven := small_prime_index D pp (pk.trans kd) small
    exact exclusive_binary_indices D ⟨seven ▸ pk.trans kd,idx⟩
  · rintro rfl
    exact index1987_square D (show 1987*1987 ∣ padicValNat 2 n from eq ▸ Nat.mul_dvd_mul_left 1987 pk)

theorem exceptional_index_gap {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (idx : 1987 ∣ padicValNat 2 n) :
    padicValNat 2 n = 1987 ∨ 3065941 ≤ padicValNat 2 n := by
  obtain ⟨k,eq,allowed⟩ := exceptional_index_cofactor D idx
  by_cases one : k=1
  · exact Or.inl (by simpa [one] using eq)
  · have apos : 0 < padicValNat 2 n := Nat.pos_of_ne_zero (fun hz => by have res := D.residue; simp [hz] at res)
    have pos := Nat.pos_of_dvd_of_pos (show k ∣ padicValNat 2 n from eq ▸ dvd_mul_left _ _) apos
    have p := allowed k.minFac (Nat.minFac_prime one) (Nat.minFac_dvd k)
    have lo := p.1.trans (Nat.minFac_le pos)
    exact Or.inr (eq ▸ Nat.mul_le_mul_left 1987 lo)

end FiveNoFive
#print axioms FiveNoFive.index1987_square
#print axioms FiveNoFive.exceptional_index_gap
