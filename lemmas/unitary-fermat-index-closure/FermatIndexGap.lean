import FermatIndexExclusions
namespace FermatIndexClosure

/-- Below index 33, only indices 20 and 24 survive these certificates. -/
theorem remaining_indices {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    let r := (padicValNat 2 n).factorization 2
    r=20 ∨ r=24 ∨ 33≤r := by
  let r := (padicValNat 2 n).factorization 2
  have pos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at pos
  have bound : 20≤r := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp (two_power_twenty h hs four)
  change r=20 ∨ r=24 ∨ 33≤r
  by_contra! fail
  have table : ∀ k : Fin 33, 20≤k.val → k.val≠20 → k.val≠24 → k.val∈excludedIndices := by decide +kernel
  exact forbidden_indices h hs four (table ⟨r,by omega⟩ bound fail.1 fail.2.1)

#print axioms remaining_indices
end FermatIndexClosure
