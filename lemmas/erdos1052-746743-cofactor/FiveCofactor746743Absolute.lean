import FiveCofactor746743Powers
import FiveBinaryFold746743Complete
namespace FiveBinaryFold746743
/-- The cofactor has two distinct prime factors above one billion without any unitary-perfect hypothesis. -/
theorem absolute_pair : ∃r s : ℕ,r.Prime ∧ s.Prime ∧ r≠s ∧ 1000000000<r ∧ 1000000000<s ∧
    r∣candidate ∧ s∣candidate :=
  FiveCofactor746743.absolute_pair_of_composite (FiveBinaryFold.denominator_math denominator) composite
end FiveBinaryFold746743
#print axioms FiveBinaryFold746743.absolute_pair
