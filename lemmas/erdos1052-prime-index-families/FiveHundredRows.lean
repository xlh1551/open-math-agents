import FiveTightUniversal
import FiveLongRangeObstructions
namespace FiveHundredRows
open FiveNoFive FiveBothOrders FiveTightOrders FiveLongRangeObstructions

def trim (rows : List (ℕ×ℕ)) := rows.filter (fun t => !(denied.contains t.1))
def rows := trim unionRows

theorem sizes : rows.length=100 ∧ (trim kept41).length=67 ∧
    (trim kept53).length=80 ∧ (trim kept53Low).length=27 := by decide +kernel

theorem exact_all {n b q : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (ba : b∣padicValNat 2 n) (qp : q.Prime) (cap : q≤1000000000) :
    q∣2^b+1 ↔ ∃d,(d,q)∈rows ∧ d∣b := by
  rw [FiveTightOrders.exact_all D big h13 ba qp cap]
  constructor
  · rintro ⟨d,row,dv⟩
    refine ⟨d,List.mem_filter.mpr ⟨row,?_⟩,dv⟩
    by_contra bad
    simp at bad
    exact forbidden D bad (dv.trans ba)
  · rintro ⟨d,row,dv⟩
    exact ⟨d,(List.mem_filter.mp row).1,dv⟩

private theorem unique_check :
    survivors.all (fun t => survivors.lookup t.1 == some t.2)=true := by decide +kernel
theorem row_unique {p q s : ℕ} (h : (p,q)∈survivors) (hs : (p,s)∈survivors) : q=s := by
  have one := beq_iff_eq.mp (List.all_eq_true.mp unique_check (p,q) h)
  have two := beq_iff_eq.mp (List.all_eq_true.mp unique_check (p,s) hs)
  exact Option.some.inj (one.symm.trans two)
end FiveHundredRows
#print axioms FiveHundredRows.exact_all
