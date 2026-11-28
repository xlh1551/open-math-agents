import FermatIndexBlock0
import FermatIndexBlock6
import FermatIndexBlock12
namespace FermatIndexClosure
theorem two_power_twenty {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    2^20∣padicValNat 2 n := by
  let m := padicValNat 2 n
  let r := m.factorization 2
  have pos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at pos
  have lo : 2≤r := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp four
  apply (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr
  change 20≤r
  by_contra! small
  have C : Rules r (EvenFiveSource.simple n) := candidate h hs four
  have cases : r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 := by omega
  rcases cases with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
  · exact exclude2 (eq ▸ C)
  · exact exclude3 (eq ▸ C)
  · exact exclude4 (eq ▸ C)
  · exact exclude5 (eq ▸ C)
  · exact exclude6 (eq ▸ C)
  · exact exclude7 (eq ▸ C)
  · exact exclude8 (eq ▸ C)
  · exact exclude9 (eq ▸ C)
  · exact exclude10 (eq ▸ C)
  · exact exclude11 (eq ▸ C)
  · exact exclude12 (eq ▸ C)
  · exact exclude13 (eq ▸ C)
  · exact exclude14 (eq ▸ C)
  · exact exclude15 (eq ▸ C)
  · exact exclude16 (eq ▸ C)
  · exact exclude17 (eq ▸ C)
  · exact exclude18 (eq ▸ C)
  · exact exclude19 (eq ▸ C)

#print axioms two_power_twenty
end FermatIndexClosure
