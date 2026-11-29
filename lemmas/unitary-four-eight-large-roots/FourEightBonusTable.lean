import FourEightBonusGroup0
import FourEightBonusGroup6
import FourEightBonusGroup12
import FourEightBonusGroup18
import FourEightBonusGroup24
import FourEightBonusGroup30
import FourEightBonusGroup36
import FourEightBonusGroup42
import FourEightBonusGroup48
import FourEightBonusGroup54
import FourEightBonusGroup60
import FourEightBonusGroup66
import FourEightBonusGroup72
import FourEightBonusGroup78
import FourEightBonusGroup84
import FourEightBonusGroup90
import FourEightBonusGroup96
namespace FourEightSupplier
open EvenFiveSource
def bonusRows : List BonusRow := rows0++rows6++rows12++rows18++rows24++rows30++rows36++rows42++rows48++rows54++rows60++rows66++rows72++rows78++rows84++rows90++rows96
theorem rows_verified : bonusRows.all validBonus=true := by
  simp only [bonusRows,List.all_append,ok0,ok6,ok12,ok18,ok24,ok30,ok36,ok42,ok48,ok54,ok60,ok66,ok72,ok78,ok84,ok90,ok96,Bool.and_self]

def hitsBonus (r : ℕ) : Bool := bonusRows.any (fun u => decide (r%u.period=u.residue))

theorem pair_of_table {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (C : Closed (simple n)) (rp : r.Prime) (dv : r∣n.factorization 5/4) (diff : r≠55511)
    (hit : hitsBonus r=true) : ∃ p q : ℕ, p≠q ∧ largeWitness n r p ∧ largeWitness n r q := by
  obtain ⟨u,mem,atRow⟩ := List.any_eq_true.mp hit
  have ok := List.all_eq_true.mp rows_verified u mem
  obtain ⟨sp,sm,sl,su,_⟩ := of_decide_eq_true ok
  exact double_for_small_supplier h hs four C rp dv diff sp sm sl su
    (bonus_divisor ok (of_decide_eq_true atRow))
end FourEightSupplier
