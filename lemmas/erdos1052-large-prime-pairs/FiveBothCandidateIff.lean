import FiveBothOrderScanAll
import FiveBothSurvivors

namespace FiveBothOrders
open FiveNoFive FiveSparseKeys

/-- No exponent-of-11 or presence-of-13 assumption is needed to classify a member of the catalog. -/
theorem candidate_divisor_iff {n b q : ℕ} {S : Finset ℕ} (D : Data n S)
    (ba : b∣padicValNat 2 n) (qp : q.Prime) (cap : q≤1000000000)
    (pool : FiveBothPool.poolTree.has q=true) :
    q∣2^b+1 ↔ ∃d,(d,q)∈survivors ∧ d∣b := by
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  constructor
  · intro hit
    have main := hit.trans (binary_lift D ba)
    have hi : 2<q := by
      have := qp.two_le
      by_contra! h
      obtain rfl : q=2 := by omega
      have := dvd_pow_self 2 (show padicValNat 2 n≠0 by omega)
      omega
    have mem := kept_of_pass D qp hi cap main (Keys.of_below pool cap passpoolTree)
    obtain ⟨d,m,dv⟩ := complete_rows q mem D main
    have eq : orderOf (-2:ZMod q)=d := exact_orders (d,q) m
    exact ⟨d,survive D m dv,eq ▸ index_order (odd.of_dvd_nat ba) hit⟩
  · rintro ⟨d,m,dv⟩
    have eq : orderOf (-2:ZMod q)=d := exact_orders (d,q) (original_of_survivor m)
    have h := orderOf_dvd_iff_pow_eq_one.mp (eq ▸ dv : orderOf (-2:ZMod q)∣b)
    rw [(odd.of_dvd_nat ba).neg_pow] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -h
end FiveBothOrders
#print axioms FiveBothOrders.candidate_divisor_iff
