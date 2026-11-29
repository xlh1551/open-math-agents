import FiveParent53LowFiltered
import FiveParent41Filtered
import FiveLowCubic
namespace FiveParentCatalog
open FiveNoFive FiveBothOrders Finset

def smallBinary (b : ℕ) := (2^b+1).primeFactors.filter (·≤1000000000)

theorem original_rows {n b q : ℕ} {S : Finset ℕ} (D : Data n S) (ba : b∣padicValNat 2 n)
    (rows : HasRows b) (qm : q∈smallBinary b) : ∃d,(d,q)∈survivors ∧ d∣b ∧ q∣n := by
  obtain ⟨mem,cap⟩ := mem_filter.mp qm
  obtain ⟨qp,hit,_⟩ := Nat.mem_primeFactors.mp mem
  obtain ⟨d,row,dv⟩ := rows qp cap hit
  have q2 : q≠2 := by
    rintro rfl
    have res := D.residue
    have bpos := Nat.pos_of_dvd_of_pos ba (show 0<padicValNat 2 n by omega)
    have even := dvd_pow_self 2 bpos.ne'
    omega
  exact ⟨d,survive D row (dv.trans ba),dv,to_n qp q2 ((hit.trans (binary_lift D ba)).trans (seed D))⟩

theorem low_exact {n b q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2)
    (ba : b∣padicValNat 2 n) (qp : q.Prime) (cap : q≤1000000000) :
    q∣2^b+1 ↔ ∃d,(d,q)∈keep53Low ∧ d∣b := by
  constructor
  · intro hit
    have qm : q∈smallBinary b := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,hit,Nat.succ_ne_zero _⟩,cap⟩
    obtain ⟨d,row,dv,qn⟩ := original_rows D ba (low_divisor_rows D big h13 low ba) qm
    exact ⟨d,filter53Low D (second_supplier_is_373 D big h13 low).1 big h13 low row qn,dv⟩
  · rintro ⟨d,m,dv⟩
    have tab : keep53Low.all (fun t => survivors.contains t)=true := by decide +kernel
    have row := original_of_survivor (List.contains_iff_mem.mp (List.all_eq_true.mp tab (d,q) m))
    have eq := exact_orders (d,q) row
    have h := orderOf_dvd_iff_pow_eq_one.mp (eq ▸ dv : orderOf (-2:ZMod q)∣b)
    have res := D.residue
    have odd := (Nat.odd_iff.mpr (show padicValNat 2 n%2=1 by omega)).of_dvd_nat ba
    rw [odd.neg_pow] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -h
end FiveParentCatalog
#print axioms FiveParentCatalog.low_exact
