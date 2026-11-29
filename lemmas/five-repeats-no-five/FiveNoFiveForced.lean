import FiveNoFiveG41m31
import FiveNoFiveG41m37
import FiveNoFiveG53m31
import FiveNoFiveG53m37
namespace FiveNoFive

theorem forced_31_37 {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 31∣n ∧ 37∣n := by
  rcases D.shape with eq|eq
  · exact ⟨forced41m31 D (eq.trans (by decide)) big h13,forced41m37 D (eq.trans (by decide)) big h13⟩
  · exact ⟨forced53m31 D (eq.trans (by decide)) big h13,forced53m37 D (eq.trans (by decide)) big h13⟩

end FiveNoFive
