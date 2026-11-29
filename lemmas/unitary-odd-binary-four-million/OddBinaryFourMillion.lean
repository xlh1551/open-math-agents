import OddBinaryWideClass24
import OddBinaryWideClass120
namespace OddBinaryIndices
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
theorem below_four_million {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (qp : q.Prime) (dv : q∣2^(padicValNat 2 n)+1) (cut : q≤4000000) : q=3 ∨ q=1942153 := by
  by_cases small : q≤250000
  · exact Or.inl (only_three_through_250000 h hs mo qp dv small)
  have large : 250000<q := by omega
  have ne : q≠3 := by omega
  obtain ⟨r,k,rp,rm,rl,rr,kp,eq,qr,qm⟩ := index_of_small_root h hs mo qp dv ne cut
  have hit := passes_wide qp rp rl rr kp eq cut qr
  have recovered := recover rp rl kp eq cut
  have G : FullGraph (recoveredIndex q) (EvenFiveSource.simple n) := recovered.symm ▸ full_graph h hs mo rm
  have cell : WideCell q := by
    rcases classes_at_prime_index h hs mo qp rp rl rm ne eq qr with one|nineteen
    · exact wide_class_24 large cut one
    · exact wide_class_120 large cut nineteen
  exact Or.inr (cell large cut hit _ G qm)

theorem exceptional_index {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (dv : 1942153∣2^(padicValNat 2 n)+1) : 80923∣padicValNat 2 n := by
  obtain ⟨r,k,rp,rm,rl,_,kp,eq,_,_⟩ := index_of_small_root h hs mo (by norm_num) dv (by decide) (by decide)
  have recov := recover rp rl kp eq (by decide)
  rw [show recoveredIndex 1942153=80923 by decide +kernel] at recov
  exact recov.symm ▸ rm
end OddBinaryIndices
