import Nerine53Complete

namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def nmxScale : ℕ := 2^62
def nmxRadix : ℕ := 2^63

/-- The current packed row stores one lower bound for each budget
from zero to fifty. A missing row contributes zero. -/
def nmxCell (zs : List ℕ) (e : ℕ) : ℕ :=
  zs.headD 0 / nmxRadix^e % nmxRadix

def nmxVal (zs : List ℕ) (e : ℕ) : ℚ := (nmxCell zs e : ℚ) / nmxScale

abbrev nmxBaseTest (L : ℕ) (zs : List ℕ) (e : ℕ) : Prop :=
  nmxCell zs e * ((L+1)^e * (2^28+1)^11) ≤ nmxScale * (L^e * (2^28)^11)

abbrev nmxStepTest (p c : ℕ) (zs : List ℕ) (e : ℕ) : Prop :=
  nmxCell zs e ≤ nmxCell zs.tail e ∧
    (c ≤ e → nmxCell zs e * (p+1) ≤ p * nmxCell zs.tail (e-c))

/-- The last row prices the large reserve and the spare slots. Each
earlier row must bound both skipping and every affordable inclusion. -/
def nmxTable (L : ℕ) : List MyxRow → List ℕ → Bool
  | [], zs => decide (∀ e ∈ List.range 51, nmxBaseTest L zs e)
  | (p,c,_)::R, zs =>
    nmxTable L R zs.tail && decide (∀ e ∈ List.range 51, nmxStepTest p c zs e)

variable {L p c e : ℕ} {zs C : List ℕ} {R : List MyxRow}

theorem nmx_tail {a : MyxRow} (ok : nmxTable L (a::R) zs = true) :
    nmxTable L R zs.tail = true := by
  obtain ⟨p,c,C⟩ := a
  rw [nmxTable, Bool.and_eq_true] at ok
  exact ok.1

theorem nmx_nil (ok : nmxTable L [] zs = true) (small : e ≤ 50) :
    nmxBaseTest L zs e := by
  rw [nmxTable, decide_eq_true_eq] at ok
  exact ok e (List.mem_range.mpr (Nat.succ_le_succ small))

theorem nmx_head (ok : nmxTable L ((p,c,C)::R) zs = true) (small : e ≤ 50) :
    nmxStepTest p c zs e := by
  rw [nmxTable, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2 e (List.mem_range.mpr (Nat.succ_le_succ small))

#print axioms nmx_tail
#print axioms nmx_nil
#print axioms nmx_head

end FiveSeedForest
