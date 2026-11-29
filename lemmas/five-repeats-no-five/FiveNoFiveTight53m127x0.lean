import FiveNoFiveTight53m127x0Part0
import FiveNoFiveTight53m127x0Part750
import FiveNoFiveTight53m127x0Part1500
import FiveNoFiveTight53m127x0Part2250
import FiveNoFiveTight53m127x0Numbers
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ctable53m127x0 : TightSpan cset53m127x0 ckeep53m127x0 false 127 0 2731 := (tight_splice (tight_splice (tight_splice (tight_splice (tight_splice cellrow53m127x0_0 (tight_splice cellrow53m127x0_50 cellrow53m127x0_100)) (tight_splice cellrow53m127x0_150 (tight_splice cellrow53m127x0_200 cellrow53m127x0_250))) (tight_splice (tight_splice cellrow53m127x0_300 (tight_splice cellrow53m127x0_350 cellrow53m127x0_400)) (tight_splice (tight_splice cellrow53m127x0_450 cellrow53m127x0_500) (tight_splice cellrow53m127x0_550 cellrow53m127x0_600)))) (tight_splice (tight_splice (tight_splice cellrow53m127x0_650 (tight_splice cellrow53m127x0_700 cellrow53m127x0_750)) (tight_splice (tight_splice cellrow53m127x0_800 cellrow53m127x0_850) (tight_splice cellrow53m127x0_900 cellrow53m127x0_950))) (tight_splice (tight_splice cellrow53m127x0_1000 (tight_splice cellrow53m127x0_1050 cellrow53m127x0_1100)) (tight_splice (tight_splice cellrow53m127x0_1150 cellrow53m127x0_1200) (tight_splice cellrow53m127x0_1250 cellrow53m127x0_1300))))) (tight_splice (tight_splice (tight_splice (tight_splice cellrow53m127x0_1350 (tight_splice cellrow53m127x0_1400 cellrow53m127x0_1450)) (tight_splice (tight_splice cellrow53m127x0_1500 cellrow53m127x0_1550) (tight_splice cellrow53m127x0_1600 cellrow53m127x0_1650))) (tight_splice (tight_splice cellrow53m127x0_1700 (tight_splice cellrow53m127x0_1750 cellrow53m127x0_1800)) (tight_splice (tight_splice cellrow53m127x0_1850 cellrow53m127x0_1900) (tight_splice cellrow53m127x0_1950 cellrow53m127x0_2000)))) (tight_splice (tight_splice (tight_splice cellrow53m127x0_2050 (tight_splice cellrow53m127x0_2100 cellrow53m127x0_2150)) (tight_splice (tight_splice cellrow53m127x0_2200 cellrow53m127x0_2250) (tight_splice cellrow53m127x0_2300 cellrow53m127x0_2350))) (tight_splice (tight_splice cellrow53m127x0_2400 (tight_splice cellrow53m127x0_2450 cellrow53m127x0_2500)) (tight_splice (tight_splice cellrow53m127x0_2550 cellrow53m127x0_2600) (tight_splice cellrow53m127x0_2650 cellrow53m127x0_2700))))))
theorem cforced53m127x0 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S=cset53m127x0.toFinset)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (floor11 : 4≤n.factorization 11) : 127∣n := by
  by_contra no
  have low := low_tight D big (flag:=false) (fun h => by contradiction) no h13 (by decide : 16383/6<2731) shape (by decide +kernel) ctable53m127x0
  apply group_mass_sharp D big shape (by decide : 2≤16383) (fun _ : ℕ => 4) (fun p pm => by by_cases eq : p=11; exact eq ▸ floor11; simpa only [if_neg eq] using rep_exp_lower D pm) cgroups53m127x0 ok53m127x0 low (csmooth53m127x0.map Prod.fst).toFinset (delta:=(701/125000:ℚ))
  · exact cdigits53m127x0 D shape
  · rw [shape];exact ccap53m127x0
  · rw [shape];exact ctotal53m127x0
end FiveNoFive
