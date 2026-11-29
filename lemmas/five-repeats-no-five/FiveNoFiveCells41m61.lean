import FiveNoFiveCells41m61Part0
import FiveNoFiveCells41m61Part750
import FiveNoFiveCells41m61Part1500
import FiveNoFiveCells41m61Part2250
import FiveNoFiveCells41m61Part3000
import FiveNoFiveCells41m61Part3750
import FiveNoFiveCells41m61Part4500
import FiveNoFiveCells41m61Part5250
import FiveNoFiveCells41m61Numbers
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ctable41m61 : Span cset41m61 ckeep41m61 61 0 5462 := (splice (splice (splice (splice (splice (splice cellrow41m61_0 (splice cellrow41m61_50 cellrow41m61_100)) (splice cellrow41m61_150 (splice cellrow41m61_200 cellrow41m61_250))) (splice (splice cellrow41m61_300 (splice cellrow41m61_350 cellrow41m61_400)) (splice (splice cellrow41m61_450 cellrow41m61_500) (splice cellrow41m61_550 cellrow41m61_600)))) (splice (splice (splice cellrow41m61_650 (splice cellrow41m61_700 cellrow41m61_750)) (splice (splice cellrow41m61_800 cellrow41m61_850) (splice cellrow41m61_900 cellrow41m61_950))) (splice (splice cellrow41m61_1000 (splice cellrow41m61_1050 cellrow41m61_1100)) (splice (splice cellrow41m61_1150 cellrow41m61_1200) (splice cellrow41m61_1250 cellrow41m61_1300))))) (splice (splice (splice (splice cellrow41m61_1350 (splice cellrow41m61_1400 cellrow41m61_1450)) (splice (splice cellrow41m61_1500 cellrow41m61_1550) (splice cellrow41m61_1600 cellrow41m61_1650))) (splice (splice cellrow41m61_1700 (splice cellrow41m61_1750 cellrow41m61_1800)) (splice (splice cellrow41m61_1850 cellrow41m61_1900) (splice cellrow41m61_1950 cellrow41m61_2000)))) (splice (splice (splice cellrow41m61_2050 (splice cellrow41m61_2100 cellrow41m61_2150)) (splice (splice cellrow41m61_2200 cellrow41m61_2250) (splice cellrow41m61_2300 cellrow41m61_2350))) (splice (splice cellrow41m61_2400 (splice cellrow41m61_2450 cellrow41m61_2500)) (splice (splice cellrow41m61_2550 cellrow41m61_2600) (splice cellrow41m61_2650 cellrow41m61_2700)))))) (splice (splice (splice (splice (splice cellrow41m61_2750 (splice cellrow41m61_2800 cellrow41m61_2850)) (splice cellrow41m61_2900 (splice cellrow41m61_2950 cellrow41m61_3000))) (splice (splice cellrow41m61_3050 (splice cellrow41m61_3100 cellrow41m61_3150)) (splice (splice cellrow41m61_3200 cellrow41m61_3250) (splice cellrow41m61_3300 cellrow41m61_3350)))) (splice (splice (splice cellrow41m61_3400 (splice cellrow41m61_3450 cellrow41m61_3500)) (splice (splice cellrow41m61_3550 cellrow41m61_3600) (splice cellrow41m61_3650 cellrow41m61_3700))) (splice (splice cellrow41m61_3750 (splice cellrow41m61_3800 cellrow41m61_3850)) (splice (splice cellrow41m61_3900 cellrow41m61_3950) (splice cellrow41m61_4000 cellrow41m61_4050))))) (splice (splice (splice (splice cellrow41m61_4100 (splice cellrow41m61_4150 cellrow41m61_4200)) (splice (splice cellrow41m61_4250 cellrow41m61_4300) (splice cellrow41m61_4350 cellrow41m61_4400))) (splice (splice cellrow41m61_4450 (splice cellrow41m61_4500 cellrow41m61_4550)) (splice (splice cellrow41m61_4600 cellrow41m61_4650) (splice cellrow41m61_4700 cellrow41m61_4750)))) (splice (splice (splice cellrow41m61_4800 (splice cellrow41m61_4850 cellrow41m61_4900)) (splice (splice cellrow41m61_4950 cellrow41m61_5000) (splice cellrow41m61_5050 cellrow41m61_5100))) (splice (splice cellrow41m61_5150 (splice cellrow41m61_5200 cellrow41m61_5250)) (splice (splice cellrow41m61_5300 cellrow41m61_5350) (splice cellrow41m61_5400 cellrow41m61_5450)))))))
theorem cforced41m61 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S=cset41m61.toFinset)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 61∣n := by
  by_contra no
  have low := low_table D no h13 (by decide : 32767/6<5462) shape (by decide +kernel) ctable41m61
  apply group_mass D big shape (by decide : 2≤32767) (fun _ : ℕ => 4) (fun _ pm => floor_if_no61 D no pm) cgroups41m61 ok41m61 low csmooth41m61.toFinset (delta:=(671/62500:ℚ))
  · rw [shape];exact cdigits41m61
  · rw [shape];exact ccap41m61
  · rw [shape];exact ctotal41m61
end FiveNoFive
