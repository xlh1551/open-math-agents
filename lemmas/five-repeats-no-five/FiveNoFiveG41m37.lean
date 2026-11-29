import FiveNoFiveG41m37Part0
import FiveNoFiveG41m37Part500
import FiveNoFiveG41m37Part1000
import FiveNoFiveG41m37Part1500
import FiveNoFiveG41m37Part2000
import FiveNoFiveG41m37Part2500
import FiveNoFiveG41m37Part3000
import FiveNoFiveG41m37Part3500
import FiveNoFiveG41m37Part4000
import FiveNoFiveG41m37Part4500
import FiveNoFiveG41m37Part5000
import FiveNoFiveG41m37Numbers
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem table41m37 : Span set41m37 keep41m37 37 0 5462 := (splice (splice (splice (splice (splice (splice row41m37_0 (splice row41m37_50 row41m37_100)) (splice row41m37_150 (splice row41m37_200 row41m37_250))) (splice (splice row41m37_300 (splice row41m37_350 row41m37_400)) (splice (splice row41m37_450 row41m37_500) (splice row41m37_550 row41m37_600)))) (splice (splice (splice row41m37_650 (splice row41m37_700 row41m37_750)) (splice (splice row41m37_800 row41m37_850) (splice row41m37_900 row41m37_950))) (splice (splice row41m37_1000 (splice row41m37_1050 row41m37_1100)) (splice (splice row41m37_1150 row41m37_1200) (splice row41m37_1250 row41m37_1300))))) (splice (splice (splice (splice row41m37_1350 (splice row41m37_1400 row41m37_1450)) (splice (splice row41m37_1500 row41m37_1550) (splice row41m37_1600 row41m37_1650))) (splice (splice row41m37_1700 (splice row41m37_1750 row41m37_1800)) (splice (splice row41m37_1850 row41m37_1900) (splice row41m37_1950 row41m37_2000)))) (splice (splice (splice row41m37_2050 (splice row41m37_2100 row41m37_2150)) (splice (splice row41m37_2200 row41m37_2250) (splice row41m37_2300 row41m37_2350))) (splice (splice row41m37_2400 (splice row41m37_2450 row41m37_2500)) (splice (splice row41m37_2550 row41m37_2600) (splice row41m37_2650 row41m37_2700)))))) (splice (splice (splice (splice (splice row41m37_2750 (splice row41m37_2800 row41m37_2850)) (splice row41m37_2900 (splice row41m37_2950 row41m37_3000))) (splice (splice row41m37_3050 (splice row41m37_3100 row41m37_3150)) (splice (splice row41m37_3200 row41m37_3250) (splice row41m37_3300 row41m37_3350)))) (splice (splice (splice row41m37_3400 (splice row41m37_3450 row41m37_3500)) (splice (splice row41m37_3550 row41m37_3600) (splice row41m37_3650 row41m37_3700))) (splice (splice row41m37_3750 (splice row41m37_3800 row41m37_3850)) (splice (splice row41m37_3900 row41m37_3950) (splice row41m37_4000 row41m37_4050))))) (splice (splice (splice (splice row41m37_4100 (splice row41m37_4150 row41m37_4200)) (splice (splice row41m37_4250 row41m37_4300) (splice row41m37_4350 row41m37_4400))) (splice (splice row41m37_4450 (splice row41m37_4500 row41m37_4550)) (splice (splice row41m37_4600 row41m37_4650) (splice row41m37_4700 row41m37_4750)))) (splice (splice (splice row41m37_4800 (splice row41m37_4850 row41m37_4900)) (splice (splice row41m37_4950 row41m37_5000) (splice row41m37_5050 row41m37_5100))) (splice (splice row41m37_5150 (splice row41m37_5200 row41m37_5250)) (splice (splice row41m37_5300 row41m37_5350) (splice row41m37_5400 row41m37_5450)))))))
theorem forced41m37 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S=set41m37.toFinset)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 37∣n := by
  by_contra no
  have low := low_table D no h13 (by decide : 32767/6<5462) shape (by decide) table41m37
  apply bound_from_table D big (by decide : 2≤32767) (slackBound:=(1/66:ℚ)) keep41m37.toFinset smooth41m37.toFinset low
  · rw [shape];exact digits41m37
  · rw [shape];exact cap41m37
  · rw [shape];exact total41m37
end FiveNoFive
