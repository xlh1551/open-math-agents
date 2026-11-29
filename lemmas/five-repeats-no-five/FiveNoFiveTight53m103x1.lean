import FiveNoFiveTight53m103x1Part0
import FiveNoFiveTight53m103x1Part750
import FiveNoFiveTight53m103x1Part1500
import FiveNoFiveTight53m103x1Part2250
import FiveNoFiveTight53m103x1Numbers
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ctable53m103x1 : TightSpan cset53m103x1 ckeep53m103x1 true 103 0 2731 := (tight_splice (tight_splice (tight_splice (tight_splice (tight_splice cellrow53m103x1_0 (tight_splice cellrow53m103x1_50 cellrow53m103x1_100)) (tight_splice cellrow53m103x1_150 (tight_splice cellrow53m103x1_200 cellrow53m103x1_250))) (tight_splice (tight_splice cellrow53m103x1_300 (tight_splice cellrow53m103x1_350 cellrow53m103x1_400)) (tight_splice (tight_splice cellrow53m103x1_450 cellrow53m103x1_500) (tight_splice cellrow53m103x1_550 cellrow53m103x1_600)))) (tight_splice (tight_splice (tight_splice cellrow53m103x1_650 (tight_splice cellrow53m103x1_700 cellrow53m103x1_750)) (tight_splice (tight_splice cellrow53m103x1_800 cellrow53m103x1_850) (tight_splice cellrow53m103x1_900 cellrow53m103x1_950))) (tight_splice (tight_splice cellrow53m103x1_1000 (tight_splice cellrow53m103x1_1050 cellrow53m103x1_1100)) (tight_splice (tight_splice cellrow53m103x1_1150 cellrow53m103x1_1200) (tight_splice cellrow53m103x1_1250 cellrow53m103x1_1300))))) (tight_splice (tight_splice (tight_splice (tight_splice cellrow53m103x1_1350 (tight_splice cellrow53m103x1_1400 cellrow53m103x1_1450)) (tight_splice (tight_splice cellrow53m103x1_1500 cellrow53m103x1_1550) (tight_splice cellrow53m103x1_1600 cellrow53m103x1_1650))) (tight_splice (tight_splice cellrow53m103x1_1700 (tight_splice cellrow53m103x1_1750 cellrow53m103x1_1800)) (tight_splice (tight_splice cellrow53m103x1_1850 cellrow53m103x1_1900) (tight_splice cellrow53m103x1_1950 cellrow53m103x1_2000)))) (tight_splice (tight_splice (tight_splice cellrow53m103x1_2050 (tight_splice cellrow53m103x1_2100 cellrow53m103x1_2150)) (tight_splice (tight_splice cellrow53m103x1_2200 cellrow53m103x1_2250) (tight_splice cellrow53m103x1_2300 cellrow53m103x1_2350))) (tight_splice (tight_splice cellrow53m103x1_2400 (tight_splice cellrow53m103x1_2450 cellrow53m103x1_2500)) (tight_splice (tight_splice cellrow53m103x1_2550 cellrow53m103x1_2600) (tight_splice cellrow53m103x1_2650 cellrow53m103x1_2700))))))
theorem cforced53m103x1 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S=cset53m103x1.toFinset)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (val11 : n.factorization 11=2) : 103∣n := by
  by_contra no
  have low := low_tight D big (flag:=true) (fun _ => val11) no h13 (by decide : 16383/6<2731) shape (by decide +kernel) ctable53m103x1
  apply group_mass_sharp D big shape (by decide : 2≤16383) (fun p : ℕ => if p=11 then 2 else 4) (fun _ pm => rep_exp_lower D pm) cgroups53m103x1 ok53m103x1 low (csmooth53m103x1.map Prod.fst).toFinset (delta:=(2621/500000:ℚ))
  · exact cdigits53m103x1 D shape
  · rw [shape];exact ccap53m103x1
  · rw [shape];exact ctotal53m103x1
end FiveNoFive
