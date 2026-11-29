import FourEightOrder38933
import FourEightOrder55511
namespace FourEightSupplier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)
theorem exclude_934393 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (four : n.factorization 5%8=4) : ¬934393∣1+5^(n.factorization 5) := by
  intro seed
  let e := n.factorization 5
  have rem : e%8=4 := four
  have eu : e=4*(e/4) := by omega
  have odd : Odd (e/4) := Nat.odd_iff.mpr (by omega)
  obtain ⟨k,hk⟩ := exponent_38933 four seed
  change e/4=38933*k at hk
  have eqn : e=155732*k := by
    calc e = 4*(e/4) := eu
         _ = 4*(38933*k) := by rw [hk]
         _ = 155732*k := by ring
  have od := odd.of_dvd_nat (show k∣e/4 from ⟨38933,hk.trans (Nat.mul_comm _ _)⟩)
  have hit := UnitaryQuinarySieve.rem_of_odd_factor (by decide : 0<155732) eqn od
  have fac : 10534646873∣1+5^155732 := divisor_of_power (fuel:=18) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hp,_,E⟩ := setup h hs
  exact UnitaryQuinarySieve.divisor_obstruction hp E (by decide) (by decide) fac hit

#print axioms exclude_934393
end FourEightSupplier
