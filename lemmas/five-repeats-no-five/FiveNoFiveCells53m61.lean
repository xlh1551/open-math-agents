import FiveNoFiveCells53m61Part0
import FiveNoFiveCells53m61Part750
import FiveNoFiveCells53m61Part1500
import FiveNoFiveCells53m61Part2250
import FiveNoFiveCells53m61Part3000
import FiveNoFiveCells53m61Part3750
import FiveNoFiveCells53m61Part4500
import FiveNoFiveCells53m61Part5250
import FiveNoFiveCells53m61Numbers
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ctable53m61 : Span cset53m61 ckeep53m61 61 0 5462 := (splice (splice (splice (splice (splice (splice cellrow53m61_0 (splice cellrow53m61_50 cellrow53m61_100)) (splice cellrow53m61_150 (splice cellrow53m61_200 cellrow53m61_250))) (splice (splice cellrow53m61_300 (splice cellrow53m61_350 cellrow53m61_400)) (splice (splice cellrow53m61_450 cellrow53m61_500) (splice cellrow53m61_550 cellrow53m61_600)))) (splice (splice (splice cellrow53m61_650 (splice cellrow53m61_700 cellrow53m61_750)) (splice (splice cellrow53m61_800 cellrow53m61_850) (splice cellrow53m61_900 cellrow53m61_950))) (splice (splice cellrow53m61_1000 (splice cellrow53m61_1050 cellrow53m61_1100)) (splice (splice cellrow53m61_1150 cellrow53m61_1200) (splice cellrow53m61_1250 cellrow53m61_1300))))) (splice (splice (splice (splice cellrow53m61_1350 (splice cellrow53m61_1400 cellrow53m61_1450)) (splice (splice cellrow53m61_1500 cellrow53m61_1550) (splice cellrow53m61_1600 cellrow53m61_1650))) (splice (splice cellrow53m61_1700 (splice cellrow53m61_1750 cellrow53m61_1800)) (splice (splice cellrow53m61_1850 cellrow53m61_1900) (splice cellrow53m61_1950 cellrow53m61_2000)))) (splice (splice (splice cellrow53m61_2050 (splice cellrow53m61_2100 cellrow53m61_2150)) (splice (splice cellrow53m61_2200 cellrow53m61_2250) (splice cellrow53m61_2300 cellrow53m61_2350))) (splice (splice cellrow53m61_2400 (splice cellrow53m61_2450 cellrow53m61_2500)) (splice (splice cellrow53m61_2550 cellrow53m61_2600) (splice cellrow53m61_2650 cellrow53m61_2700)))))) (splice (splice (splice (splice (splice cellrow53m61_2750 (splice cellrow53m61_2800 cellrow53m61_2850)) (splice cellrow53m61_2900 (splice cellrow53m61_2950 cellrow53m61_3000))) (splice (splice cellrow53m61_3050 (splice cellrow53m61_3100 cellrow53m61_3150)) (splice (splice cellrow53m61_3200 cellrow53m61_3250) (splice cellrow53m61_3300 cellrow53m61_3350)))) (splice (splice (splice cellrow53m61_3400 (splice cellrow53m61_3450 cellrow53m61_3500)) (splice (splice cellrow53m61_3550 cellrow53m61_3600) (splice cellrow53m61_3650 cellrow53m61_3700))) (splice (splice cellrow53m61_3750 (splice cellrow53m61_3800 cellrow53m61_3850)) (splice (splice cellrow53m61_3900 cellrow53m61_3950) (splice cellrow53m61_4000 cellrow53m61_4050))))) (splice (splice (splice (splice cellrow53m61_4100 (splice cellrow53m61_4150 cellrow53m61_4200)) (splice (splice cellrow53m61_4250 cellrow53m61_4300) (splice cellrow53m61_4350 cellrow53m61_4400))) (splice (splice cellrow53m61_4450 (splice cellrow53m61_4500 cellrow53m61_4550)) (splice (splice cellrow53m61_4600 cellrow53m61_4650) (splice cellrow53m61_4700 cellrow53m61_4750)))) (splice (splice (splice cellrow53m61_4800 (splice cellrow53m61_4850 cellrow53m61_4900)) (splice (splice cellrow53m61_4950 cellrow53m61_5000) (splice cellrow53m61_5050 cellrow53m61_5100))) (splice (splice cellrow53m61_5150 (splice cellrow53m61_5200 cellrow53m61_5250)) (splice (splice cellrow53m61_5300 cellrow53m61_5350) (splice cellrow53m61_5400 cellrow53m61_5450)))))))
theorem cforced53m61 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S=cset53m61.toFinset)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 61∣n := by
  by_contra no
  have low := low_table D no h13 (by decide : 32767/6<5462) shape (by decide +kernel) ctable53m61
  apply group_mass D big shape (by decide : 2≤32767) (fun _ : ℕ => 4) (fun _ pm => floor_if_no61 D no pm) cgroups53m61 ok53m61 low csmooth53m61.toFinset (delta:=(5423/500000:ℚ))
  · rw [shape];exact cdigits53m61
  · rw [shape];exact ccap53m61
  · rw [shape];exact ctotal53m61
end FiveNoFive
