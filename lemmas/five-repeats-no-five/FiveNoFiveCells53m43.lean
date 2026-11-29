import FiveNoFiveCells53m43Part0
import FiveNoFiveCells53m43Part750
import FiveNoFiveCells53m43Part1500
import FiveNoFiveCells53m43Part2250
import FiveNoFiveCells53m43Part3000
import FiveNoFiveCells53m43Part3750
import FiveNoFiveCells53m43Part4500
import FiveNoFiveCells53m43Part5250
import FiveNoFiveCells53m43Numbers
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ctable53m43 : Span cset53m43 ckeep53m43 43 0 5462 := (splice (splice (splice (splice (splice (splice cellrow53m43_0 (splice cellrow53m43_50 cellrow53m43_100)) (splice cellrow53m43_150 (splice cellrow53m43_200 cellrow53m43_250))) (splice (splice cellrow53m43_300 (splice cellrow53m43_350 cellrow53m43_400)) (splice (splice cellrow53m43_450 cellrow53m43_500) (splice cellrow53m43_550 cellrow53m43_600)))) (splice (splice (splice cellrow53m43_650 (splice cellrow53m43_700 cellrow53m43_750)) (splice (splice cellrow53m43_800 cellrow53m43_850) (splice cellrow53m43_900 cellrow53m43_950))) (splice (splice cellrow53m43_1000 (splice cellrow53m43_1050 cellrow53m43_1100)) (splice (splice cellrow53m43_1150 cellrow53m43_1200) (splice cellrow53m43_1250 cellrow53m43_1300))))) (splice (splice (splice (splice cellrow53m43_1350 (splice cellrow53m43_1400 cellrow53m43_1450)) (splice (splice cellrow53m43_1500 cellrow53m43_1550) (splice cellrow53m43_1600 cellrow53m43_1650))) (splice (splice cellrow53m43_1700 (splice cellrow53m43_1750 cellrow53m43_1800)) (splice (splice cellrow53m43_1850 cellrow53m43_1900) (splice cellrow53m43_1950 cellrow53m43_2000)))) (splice (splice (splice cellrow53m43_2050 (splice cellrow53m43_2100 cellrow53m43_2150)) (splice (splice cellrow53m43_2200 cellrow53m43_2250) (splice cellrow53m43_2300 cellrow53m43_2350))) (splice (splice cellrow53m43_2400 (splice cellrow53m43_2450 cellrow53m43_2500)) (splice (splice cellrow53m43_2550 cellrow53m43_2600) (splice cellrow53m43_2650 cellrow53m43_2700)))))) (splice (splice (splice (splice (splice cellrow53m43_2750 (splice cellrow53m43_2800 cellrow53m43_2850)) (splice cellrow53m43_2900 (splice cellrow53m43_2950 cellrow53m43_3000))) (splice (splice cellrow53m43_3050 (splice cellrow53m43_3100 cellrow53m43_3150)) (splice (splice cellrow53m43_3200 cellrow53m43_3250) (splice cellrow53m43_3300 cellrow53m43_3350)))) (splice (splice (splice cellrow53m43_3400 (splice cellrow53m43_3450 cellrow53m43_3500)) (splice (splice cellrow53m43_3550 cellrow53m43_3600) (splice cellrow53m43_3650 cellrow53m43_3700))) (splice (splice cellrow53m43_3750 (splice cellrow53m43_3800 cellrow53m43_3850)) (splice (splice cellrow53m43_3900 cellrow53m43_3950) (splice cellrow53m43_4000 cellrow53m43_4050))))) (splice (splice (splice (splice cellrow53m43_4100 (splice cellrow53m43_4150 cellrow53m43_4200)) (splice (splice cellrow53m43_4250 cellrow53m43_4300) (splice cellrow53m43_4350 cellrow53m43_4400))) (splice (splice cellrow53m43_4450 (splice cellrow53m43_4500 cellrow53m43_4550)) (splice (splice cellrow53m43_4600 cellrow53m43_4650) (splice cellrow53m43_4700 cellrow53m43_4750)))) (splice (splice (splice cellrow53m43_4800 (splice cellrow53m43_4850 cellrow53m43_4900)) (splice (splice cellrow53m43_4950 cellrow53m43_5000) (splice cellrow53m43_5050 cellrow53m43_5100))) (splice (splice cellrow53m43_5150 (splice cellrow53m43_5200 cellrow53m43_5250)) (splice (splice cellrow53m43_5300 cellrow53m43_5350) (splice cellrow53m43_5400 cellrow53m43_5450)))))))
theorem cforced53m43 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S=cset53m43.toFinset)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 43∣n := by
  by_contra no
  have low := low_table D no h13 (by decide : 32767/6<5462) shape (by decide +kernel) ctable53m43
  apply group_mass D big shape (by decide : 2≤32767) (fun p : ℕ => if p=11 then 2 else 4) (fun _ pm => rep_exp_lower D pm) cgroups53m43 ok53m43 low csmooth53m43.toFinset (delta:=(2681/250000:ℚ))
  · rw [shape];exact cdigits53m43
  · rw [shape];exact ccap53m43
  · rw [shape];exact ctotal53m43
end FiveNoFive
