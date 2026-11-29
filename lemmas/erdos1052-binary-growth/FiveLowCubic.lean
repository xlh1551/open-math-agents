import FiveBothCubicGrowth
import FiveSmallBinaryClassification
namespace FiveBothOrders
open FiveNoFive Finset
set_option maxRecDepth 10000

theorem low_divisor_rows {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2)
    (ba : b∣padicValNat 2 n) : HasRows b := by
  intro q qp cap hit
  obtain ⟨d,m,_⟩ := (FiveBinaryPool.small_seed_iff D big h13 low qp cap).mp (hit.trans (binary_lift D ba))
  have into : FiveBinaryPool.allowed.all (fun t => allowed.contains t)=true := by decide +kernel
  have raw : FiveBinaryPool.allowed.all (fun t => FiveBinaryPool.rows.contains t)=true := by decide +kernel
  have x := FiveBinaryPool.row_exact (List.contains_iff_mem.mp (List.all_eq_true.mp raw (d,q) m))
  have residue := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have dv := index_order (odd.of_dvd_nat ba) hit
  rw [x] at dv
  exact ⟨d,List.contains_iff_mem.mp (List.all_eq_true.mp into (d,q) m),dv⟩

theorem low_small_cubic {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2)
    (ba : b∣padicValNat 2 n) :
    (∏q∈(2^b+1).primeFactors.filter (·≤1000000000),q)^2≤54*b^3 :=
  small_cubic_of_rows D ba (low_divisor_rows D big h13 low ba)

theorem low_large_cubic {n b B : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2)
    (ba : b∣padicValNat 2 n) :
    let L := (2^b+1).primeFactors.filter (fun q => 1000000000<q)
    (∀q∈L,q≤B) → (2^b+1)^2 ≤ 54*b^3*(B^L.card)^2 :=
  large_cubic_of_rows D ba (low_divisor_rows D big h13 low ba)
end FiveBothOrders
#print axioms FiveBothOrders.low_small_cubic
#print axioms FiveBothOrders.low_large_cubic
