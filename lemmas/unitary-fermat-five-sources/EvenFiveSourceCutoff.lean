import EvenFiveSourceCertificate
import EvenFiveSourceTable
namespace EvenFiveSource
theorem cutoff {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime)
    (qp : q.Prime) (qr : q%120=19) (qd : q∣(2^(2^((padicValNat 2 n).factorization 2))+1)+1) :
    61819≤q := by
  by_contra! small
  let k := q/120
  have eq : 120*k+19=q := by dsimp [k]; omega
  obtain ⟨c,verified⟩ := verified_table k (by dsimp [k]; omega)
  rw [eq] at verified
  exact SourceCheck.excludes h hs four fp qp qr qd c verified

#print axioms cutoff
end EvenFiveSource
