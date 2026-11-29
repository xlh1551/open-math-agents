import FiveNoFiveCells41m43
import FiveNoFiveCells41m61
import FiveNoFiveCells53m43
import FiveNoFiveCells53m61
namespace FiveNoFive
theorem four_forced {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 31∣n ∧ 37∣n ∧ 43∣n ∧ 61∣n := by
  obtain ⟨h31,h37⟩ := forced_31_37 D big h13
  refine ⟨h31,h37,?_⟩
  rcases D.shape with eq|eq
  · exact ⟨cforced41m43 D (eq.trans (by decide)) big h13,cforced41m61 D (eq.trans (by decide)) big h13⟩
  · exact ⟨cforced53m43 D (eq.trans (by decide)) big h13,cforced53m61 D (eq.trans (by decide)) big h13⟩

theorem unique_parent_of_31 {n p : ℕ} {S : Finset ℕ} (D : Data n S) (h61 : 61∣n)
    (pm : p∈n.primeFactors) (contr : 31∣1+p^n.factorization p) : p=61 := by
  by_contra ne
  have pr : Nat.Prime 61 := by norm_num1
  apply separated D pm (Nat.mem_primeFactors.mpr ⟨pr,h61,D.perfect.2.ne'⟩) ne
    (by norm_num1 : Nat.Prime 31) (by decide) (outside_actual D (by decide)) contr
  rw [simple D pr (by decide) h61 (outside_actual D (by decide))]
  decide
end FiveNoFive
