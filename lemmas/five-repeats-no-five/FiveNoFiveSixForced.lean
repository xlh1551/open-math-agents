import FiveNoFiveDeep41m67x0
import FiveNoFiveDeep41m67x1
import FiveNoFiveDeep41m73x0
import FiveNoFiveDeep41m73x1
import FiveNoFiveDeep53m67x0
import FiveNoFiveDeep53m67x1
import FiveNoFiveDeep53m73x0
import FiveNoFiveDeep53m73x1
namespace FiveNoFive
private theorem four_of_even {u : ℕ} (e : u%2=0) (lo : 2≤u) (ne : u≠2) : 4≤u := by omega
set_option maxHeartbeats 1600000 in
theorem six_forced {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) : 31∣n ∧ 37∣n ∧ 43∣n ∧ 61∣n ∧ 67∣n ∧ 73∣n := by
  obtain ⟨h31,h37,h43,h61⟩ := four_forced D big h13
  refine ⟨h31,h37,h43,h61,?_⟩
  have mem : 11∈S := by rcases D.shape with eq|eq <;> rw [eq] <;> decide
  have ev := all_repeated_even D mem
  have lo := ((by norm_num1 : Nat.Prime 11).pow_dvd_iff_le_factorization D.perfect.2.ne').mp ((D.repeated 11).mp mem).2.2
  by_cases value : n.factorization 11=2
  · rcases D.shape with eq|eq
    · exact ⟨cforced41m67x1 D (eq.trans (by decide)) big h13 value,cforced41m73x1 D (eq.trans (by decide)) big h13 value⟩
    · exact ⟨cforced53m67x1 D (eq.trans (by decide)) big h13 value,cforced53m73x1 D (eq.trans (by decide)) big h13 value⟩
  · have large : 4≤n.factorization 11 := four_of_even ev lo value
    rcases D.shape with eq|eq
    · exact ⟨cforced41m67x0 D (eq.trans (by decide)) big h13 large,cforced41m73x0 D (eq.trans (by decide)) big h13 large⟩
    · exact ⟨cforced53m67x0 D (eq.trans (by decide)) big h13 large,cforced53m73x0 D (eq.trans (by decide)) big h13 large⟩
theorem unique_parent_of_37 {n p : ℕ} {S : Finset ℕ} (D : Data n S) (h73 : 73∣n)
    (pm : p∈n.primeFactors) (contr : 37∣1+p^n.factorization p) : p=73 := by
  by_contra ne
  have pr : Nat.Prime 73 := by norm_num1
  apply separated D pm (Nat.mem_primeFactors.mpr ⟨pr,h73,D.perfect.2.ne'⟩) ne
    (by norm_num1 : Nat.Prime 37) (by decide) (outside_actual D (by decide)) contr
  rw [simple D pr (by decide) h73 (outside_actual D (by decide))]
  decide
end FiveNoFive
