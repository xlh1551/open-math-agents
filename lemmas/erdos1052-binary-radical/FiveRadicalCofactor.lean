import FiveBinaryRadical
namespace FiveBothRadical
open FiveNoFive FiveBothOrders

/-- All primes introduced by raising an exponent beyond its radical exceed a billion. -/
theorem cofactor_of_rows {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (ba : b∣padicValNat 2 n) (rows : HasRows b) :
    ∃ C : ℕ, 2^b+1=(2^(rad b)+1)*C ∧ Nat.Coprime (2^(rad b)+1) C ∧
       (∀q : ℕ, q.Prime → q∣C → 1000000000<q) := by
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  obtain ⟨C,eq⟩ := OddFiveSeeds.odd_divisor_seed (b:=2) (odd.of_dvd_nat ba) (rad_dvd b)
  have sq := (seed_squarefree D).squarefree_of_dvd (binary_lift D ba)
  rw [eq] at sq
  have cop := Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul sq)
  refine ⟨C,eq,cop,?_⟩
  intro q qp qc
  by_contra! small
  have hit : q∣2^b+1 := eq ▸ dvd_mul_of_dvd_right qc _
  have common := (small_iff_rad_of_rows D ba rows qp small).mp hit
  exact qp.not_dvd_one (cop ▸ Nat.dvd_gcd common qc)

theorem low_cofactor {n b : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (low : n.factorization 11=2) (ba : b∣padicValNat 2 n) :
    ∃ C : ℕ, 2^b+1=(2^(rad b)+1)*C ∧ Nat.Coprime (2^(rad b)+1) C ∧
       (∀q : ℕ, q.Prime → q∣C → 1000000000<q) :=
  cofactor_of_rows D ba (low_divisor_rows D big h13 low ba)
end FiveBothRadical
#print axioms FiveBothRadical.low_cofactor
