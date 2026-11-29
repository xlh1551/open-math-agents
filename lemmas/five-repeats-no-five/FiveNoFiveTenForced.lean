import FiveNoFiveTight41m103x0
import FiveNoFiveTight41m103x1
import FiveNoFiveTight41m127x0
import FiveNoFiveTight41m127x1
import FiveNoFiveTight41m151x0
import FiveNoFiveTight41m151x1
import FiveNoFiveTight41m157x0
import FiveNoFiveTight41m157x1
import FiveNoFiveTight53m103x0
import FiveNoFiveTight53m103x1
import FiveNoFiveTight53m127x0
import FiveNoFiveTight53m127x1
import FiveNoFiveTight53m151x0
import FiveNoFiveTight53m151x1
import FiveNoFiveTight53m157x0
import FiveNoFiveTight53m157x1
import FiveNoFiveLastEleven
namespace FiveNoFive
private theorem large_of_even {j : ℕ} (e : j%2=0) (lo : 2≤j) (ne : j≠2) : 4≤j := by omega
theorem ten_forced {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) : 31∣n ∧ 37∣n ∧ 43∣n ∧ 61∣n ∧ 67∣n ∧ 73∣n ∧ 103∣n ∧ 127∣n ∧ 151∣n ∧ 157∣n := by
  obtain ⟨a,b,c,d,e,f⟩ := six_forced D big h13
  refine ⟨a,b,c,d,e,f,?_⟩
  have mem : 11∈S := by rcases D.shape with eq|eq <;> rw [eq] <;> decide
  have ev := all_repeated_even D mem
  have lo := ((by norm_num1 : Nat.Prime 11).pow_dvd_iff_le_factorization D.perfect.2.ne').mp ((D.repeated 11).mp mem).2.2
  by_cases h : n.factorization 11=2
  · rcases D.shape with eq|eq
    · exact ⟨cforced41m103x1 D (eq.trans (by decide)) big h13 h,
        cforced41m127x1 D (eq.trans (by decide)) big h13 h,
        cforced41m151x1 D (eq.trans (by decide)) big h13 h,
        cforced41m157x1 D (eq.trans (by decide)) big h13 h⟩
    · exact ⟨cforced53m103x1 D (eq.trans (by decide)) big h13 h,
        cforced53m127x1 D (eq.trans (by decide)) big h13 h,
        cforced53m151x1 D (eq.trans (by decide)) big h13 h,
        cforced53m157x1 D (eq.trans (by decide)) big h13 h⟩
  · have g := large_of_even ev lo h
    rcases D.shape with eq|eq
    · exact ⟨cforced41m103x0 D (eq.trans (by decide)) big h13 g,
        cforced41m127x0 D (eq.trans (by decide)) big h13 g,
        cforced41m151x0 D (eq.trans (by decide)) big h13 g,
        cforced41m157x0 D (eq.trans (by decide)) big h13 g⟩
    · exact ⟨cforced53m103x0 D (eq.trans (by decide)) big h13 g,
        cforced53m127x0 D (eq.trans (by decide)) big h13 g,
        cforced53m151x0 D (eq.trans (by decide)) big h13 g,
        cforced53m157x0 D (eq.trans (by decide)) big h13 g⟩
theorem unique_parent_of_13 {n p : ℕ} {S : Finset ℕ} (D : Data n S) (h103 : 103∣n)
    (pm : p∈n.primeFactors) (contr : 13∣1+p^n.factorization p) : p=103 := by
  by_contra ne
  have pr : Nat.Prime 103 := by norm_num1
  apply separated D pm (Nat.mem_primeFactors.mpr ⟨pr,h103,D.perfect.2.ne'⟩) ne
    (by norm_num1 : Nat.Prime 13) (by decide) (outside_actual D (by decide)) contr
  rw [simple D pr (by decide) h103 (outside_actual D (by decide))]
  decide
end FiveNoFive
