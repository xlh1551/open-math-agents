import FiveTightOrders
import FiveBothReducedTable
import FiveTightTwelve
import FivePackingAllCounts
namespace FiveTightOrders
open FiveNoFive FiveBothOrders FiveParentCatalog Finset

theorem exact_all {n b q : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (ba : b∣padicValNat 2 n) (qp : q.Prime) (cap : q≤1000000000) :
    q∣2^b+1 ↔ ∃d,(d,q)∈unionRows ∧ d∣b := by
  rw [reduced_divisor_iff D big h13 ba qp cap]
  constructor
  · rintro ⟨d,row,dv⟩
    exact ⟨d,global_refine D big h13 row (dv.trans ba),dv⟩
  · rintro ⟨d,row,dv⟩
    have tab : unionRows.all (fun t => survivors.contains t)=true := by decide +kernel
    exact ⟨d,List.contains_iff_mem.mp (List.all_eq_true.mp tab (d,q) row),dv⟩

def period := (unionRows.map Prod.fst).toFinset.lcm id

theorem bounded_order {d q : ℕ} (row : (d,q)∈unionRows) : d∣period := by
  unfold period
  apply Finset.dvd_lcm (b:=d)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(d,q),row,rfl⟩)

theorem same_factors {n n' b c : ℕ} {S S' : Finset ℕ}
    (D : Data n S) (D' : Data n' S') (big : 25≤padicValNat 2 n) (big' : 25≤padicValNat 2 n')
    (h13 : 13∣n) (h13' : 13∣n') (ba : b∣padicValNat 2 n) (ca : c∣padicValNat 2 n')
    (same : b.gcd period=c.gcd period) : smallBinary b=smallBinary c := by
  have forward {x y k l : ℕ} {A B : Finset ℕ} (one : Data k A) (two : Data l B)
      (ak : 25≤padicValNat 2 k) (al : 25≤padicValNat 2 l) (hk : 13∣k) (hl : 13∣l)
      (xk : x∣padicValNat 2 k) (yl : y∣padicValNat 2 l) (eq : x.gcd period=y.gcd period) :
      smallBinary x⊆smallBinary y := by
    intro q qm
    obtain ⟨m,cap⟩ := mem_filter.mp qm
    obtain ⟨qp,hit,_⟩ := Nat.mem_primeFactors.mp m
    obtain ⟨d,row,dx⟩ := (exact_all one ak hk xk qp cap).mp hit
    have dg := Nat.dvd_gcd dx (bounded_order row)
    rw [eq] at dg
    have hy := (exact_all two al hl yl qp cap).mpr ⟨d,row,dg.trans (Nat.gcd_dvd_left _ _)⟩
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,hy,Nat.succ_ne_zero _⟩,cap⟩
  exact Finset.Subset.antisymm (forward D D' big big' h13 h13' ba ca same)
    (forward D' D big' big h13' h13 ca ba same.symm)
end FiveTightOrders
#print axioms FiveTightOrders.exact_all
#print axioms FiveTightOrders.same_factors
