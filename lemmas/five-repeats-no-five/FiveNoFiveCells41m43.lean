import FiveNoFiveCells41m43Part0
import FiveNoFiveCells41m43Part750
import FiveNoFiveCells41m43Part1500
import FiveNoFiveCells41m43Part2250
import FiveNoFiveCells41m43Part3000
import FiveNoFiveCells41m43Part3750
import FiveNoFiveCells41m43Part4500
import FiveNoFiveCells41m43Part5250
import FiveNoFiveCells41m43Numbers
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ctable41m43 : Span cset41m43 ckeep41m43 43 0 5462 := (splice (splice (splice (splice (splice (splice cellrow41m43_0 (splice cellrow41m43_50 cellrow41m43_100)) (splice cellrow41m43_150 (splice cellrow41m43_200 cellrow41m43_250))) (splice (splice cellrow41m43_300 (splice cellrow41m43_350 cellrow41m43_400)) (splice (splice cellrow41m43_450 cellrow41m43_500) (splice cellrow41m43_550 cellrow41m43_600)))) (splice (splice (splice cellrow41m43_650 (splice cellrow41m43_700 cellrow41m43_750)) (splice (splice cellrow41m43_800 cellrow41m43_850) (splice cellrow41m43_900 cellrow41m43_950))) (splice (splice cellrow41m43_1000 (splice cellrow41m43_1050 cellrow41m43_1100)) (splice (splice cellrow41m43_1150 cellrow41m43_1200) (splice cellrow41m43_1250 cellrow41m43_1300))))) (splice (splice (splice (splice cellrow41m43_1350 (splice cellrow41m43_1400 cellrow41m43_1450)) (splice (splice cellrow41m43_1500 cellrow41m43_1550) (splice cellrow41m43_1600 cellrow41m43_1650))) (splice (splice cellrow41m43_1700 (splice cellrow41m43_1750 cellrow41m43_1800)) (splice (splice cellrow41m43_1850 cellrow41m43_1900) (splice cellrow41m43_1950 cellrow41m43_2000)))) (splice (splice (splice cellrow41m43_2050 (splice cellrow41m43_2100 cellrow41m43_2150)) (splice (splice cellrow41m43_2200 cellrow41m43_2250) (splice cellrow41m43_2300 cellrow41m43_2350))) (splice (splice cellrow41m43_2400 (splice cellrow41m43_2450 cellrow41m43_2500)) (splice (splice cellrow41m43_2550 cellrow41m43_2600) (splice cellrow41m43_2650 cellrow41m43_2700)))))) (splice (splice (splice (splice (splice cellrow41m43_2750 (splice cellrow41m43_2800 cellrow41m43_2850)) (splice cellrow41m43_2900 (splice cellrow41m43_2950 cellrow41m43_3000))) (splice (splice cellrow41m43_3050 (splice cellrow41m43_3100 cellrow41m43_3150)) (splice (splice cellrow41m43_3200 cellrow41m43_3250) (splice cellrow41m43_3300 cellrow41m43_3350)))) (splice (splice (splice cellrow41m43_3400 (splice cellrow41m43_3450 cellrow41m43_3500)) (splice (splice cellrow41m43_3550 cellrow41m43_3600) (splice cellrow41m43_3650 cellrow41m43_3700))) (splice (splice cellrow41m43_3750 (splice cellrow41m43_3800 cellrow41m43_3850)) (splice (splice cellrow41m43_3900 cellrow41m43_3950) (splice cellrow41m43_4000 cellrow41m43_4050))))) (splice (splice (splice (splice cellrow41m43_4100 (splice cellrow41m43_4150 cellrow41m43_4200)) (splice (splice cellrow41m43_4250 cellrow41m43_4300) (splice cellrow41m43_4350 cellrow41m43_4400))) (splice (splice cellrow41m43_4450 (splice cellrow41m43_4500 cellrow41m43_4550)) (splice (splice cellrow41m43_4600 cellrow41m43_4650) (splice cellrow41m43_4700 cellrow41m43_4750)))) (splice (splice (splice cellrow41m43_4800 (splice cellrow41m43_4850 cellrow41m43_4900)) (splice (splice cellrow41m43_4950 cellrow41m43_5000) (splice cellrow41m43_5050 cellrow41m43_5100))) (splice (splice cellrow41m43_5150 (splice cellrow41m43_5200 cellrow41m43_5250)) (splice (splice cellrow41m43_5300 cellrow41m43_5350) (splice cellrow41m43_5400 cellrow41m43_5450)))))))
theorem cforced41m43 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S=cset41m43.toFinset)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 43∣n := by
  by_contra no
  have low := low_table D no h13 (by decide : 32767/6<5462) shape (by decide +kernel) ctable41m43
  apply group_mass D big shape (by decide : 2≤32767) (fun p : ℕ => if p=11 then 2 else 4) (fun _ pm => rep_exp_lower D pm) cgroups41m43 ok41m43 low csmooth41m43.toFinset (delta:=(5307/500000:ℚ))
  · rw [shape];exact cdigits41m43
  · rw [shape];exact ccap41m43
  · rw [shape];exact ctotal41m43
end FiveNoFive
