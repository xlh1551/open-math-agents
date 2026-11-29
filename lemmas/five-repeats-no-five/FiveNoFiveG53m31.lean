import FiveNoFiveG53m31Part0
import FiveNoFiveG53m31Part500
import FiveNoFiveG53m31Part1000
import FiveNoFiveG53m31Part1500
import FiveNoFiveG53m31Part2000
import FiveNoFiveG53m31Part2500
import FiveNoFiveG53m31Numbers
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem table53m31 : Span set53m31 keep53m31 31 0 2731 := (splice (splice (splice (splice (splice row53m31_0 (splice row53m31_50 row53m31_100)) (splice row53m31_150 (splice row53m31_200 row53m31_250))) (splice (splice row53m31_300 (splice row53m31_350 row53m31_400)) (splice (splice row53m31_450 row53m31_500) (splice row53m31_550 row53m31_600)))) (splice (splice (splice row53m31_650 (splice row53m31_700 row53m31_750)) (splice (splice row53m31_800 row53m31_850) (splice row53m31_900 row53m31_950))) (splice (splice row53m31_1000 (splice row53m31_1050 row53m31_1100)) (splice (splice row53m31_1150 row53m31_1200) (splice row53m31_1250 row53m31_1300))))) (splice (splice (splice (splice row53m31_1350 (splice row53m31_1400 row53m31_1450)) (splice (splice row53m31_1500 row53m31_1550) (splice row53m31_1600 row53m31_1650))) (splice (splice row53m31_1700 (splice row53m31_1750 row53m31_1800)) (splice (splice row53m31_1850 row53m31_1900) (splice row53m31_1950 row53m31_2000)))) (splice (splice (splice row53m31_2050 (splice row53m31_2100 row53m31_2150)) (splice (splice row53m31_2200 row53m31_2250) (splice row53m31_2300 row53m31_2350))) (splice (splice row53m31_2400 (splice row53m31_2450 row53m31_2500)) (splice (splice row53m31_2550 row53m31_2600) (splice row53m31_2650 row53m31_2700))))))
theorem forced53m31 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S=set53m31.toFinset)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 31∣n := by
  by_contra no
  have low := low_table D no h13 (by decide : 16383/6<2731) shape (by decide) table53m31
  apply bound_from_table D big (by decide : 2≤16383) (slackBound:=(1/44:ℚ)) keep53m31.toFinset smooth53m31.toFinset low
  · rw [shape];exact digits53m31
  · rw [shape];exact cap53m31
  · rw [shape];exact total53m31
end FiveNoFive
