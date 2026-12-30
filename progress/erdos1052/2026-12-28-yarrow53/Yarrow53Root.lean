import Yarrow53Level

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n q s : ℕ} {S : Finset ℕ}

/-- An ordinary outside prime supplied by a repeated prime power. -/
def yrrRoot (n : ℕ) (S : Finset ℕ) (q : ℕ) : Prop :=
  ∃ s ∈ S, q ∣ crdPower n s+1

theorem yrr_stride (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (four : 4 ∣ n.factorization 11)
    (qm : q ∈ crdOutside n S \ S) (sm : s ∈ S) (hit : q ∣ crdPower n s+1) :
    3 * 2^(yrrLevel s+1) ∣ q-1 := by
  obtain ⟨qo, out⟩ := mem_sdiff.mp qm
  obtain ⟨_, pr, res⟩ := crl_plain D qo out
  have dv := yrr_order (s := s) pr (by omega) (yrr_level D large shape four sm) hit
  exact ((show Nat.Coprime 3 2 by decide).pow_right _).mul_dvd_of_dvd_of_dvd
    (by omega) dv

theorem yrr_root (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (four : 4 ∣ n.factorization 11)
    (qm : q ∈ crdOutside n S \ S) (hit : yrrRoot n S q) :
    3072 ∣ q-1 ∧ (24576 ∣ q-1 ∨ q ∣ crdPower n 17+1) := by
  obtain ⟨s, sm, dv⟩ := hit
  have step := yrr_stride D large shape four qm sm dv
  by_cases eq : s = 17
  · subst s
    exact ⟨step, Or.inr dv⟩
  have low : 12 ≤ yrrLevel s := by
    unfold yrrLevel
    rw [if_neg eq]
    split_ifs <;> decide
  have wide : 24576 ∣ q-1 :=
    (Nat.mul_dvd_mul_left 3 (pow_dvd_pow 2 (Nat.succ_le_succ low))).trans step
  exact ⟨(by decide : 3072 ∣ 24576).trans wide, Or.inl wide⟩

#print axioms yrr_stride
#print axioms yrr_root

end FiveSeedForest
