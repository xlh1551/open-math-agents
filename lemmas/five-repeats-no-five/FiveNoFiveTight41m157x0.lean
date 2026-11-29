import FiveNoFiveTight41m157x0Part0
import FiveNoFiveTight41m157x0Part750
import FiveNoFiveTight41m157x0Part1500
import FiveNoFiveTight41m157x0Part2250
import FiveNoFiveTight41m157x0Numbers
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ctable41m157x0 : TightSpan cset41m157x0 ckeep41m157x0 false 157 0 2731 := (tight_splice (tight_splice (tight_splice (tight_splice (tight_splice cellrow41m157x0_0 (tight_splice cellrow41m157x0_50 cellrow41m157x0_100)) (tight_splice cellrow41m157x0_150 (tight_splice cellrow41m157x0_200 cellrow41m157x0_250))) (tight_splice (tight_splice cellrow41m157x0_300 (tight_splice cellrow41m157x0_350 cellrow41m157x0_400)) (tight_splice (tight_splice cellrow41m157x0_450 cellrow41m157x0_500) (tight_splice cellrow41m157x0_550 cellrow41m157x0_600)))) (tight_splice (tight_splice (tight_splice cellrow41m157x0_650 (tight_splice cellrow41m157x0_700 cellrow41m157x0_750)) (tight_splice (tight_splice cellrow41m157x0_800 cellrow41m157x0_850) (tight_splice cellrow41m157x0_900 cellrow41m157x0_950))) (tight_splice (tight_splice cellrow41m157x0_1000 (tight_splice cellrow41m157x0_1050 cellrow41m157x0_1100)) (tight_splice (tight_splice cellrow41m157x0_1150 cellrow41m157x0_1200) (tight_splice cellrow41m157x0_1250 cellrow41m157x0_1300))))) (tight_splice (tight_splice (tight_splice (tight_splice cellrow41m157x0_1350 (tight_splice cellrow41m157x0_1400 cellrow41m157x0_1450)) (tight_splice (tight_splice cellrow41m157x0_1500 cellrow41m157x0_1550) (tight_splice cellrow41m157x0_1600 cellrow41m157x0_1650))) (tight_splice (tight_splice cellrow41m157x0_1700 (tight_splice cellrow41m157x0_1750 cellrow41m157x0_1800)) (tight_splice (tight_splice cellrow41m157x0_1850 cellrow41m157x0_1900) (tight_splice cellrow41m157x0_1950 cellrow41m157x0_2000)))) (tight_splice (tight_splice (tight_splice cellrow41m157x0_2050 (tight_splice cellrow41m157x0_2100 cellrow41m157x0_2150)) (tight_splice (tight_splice cellrow41m157x0_2200 cellrow41m157x0_2250) (tight_splice cellrow41m157x0_2300 cellrow41m157x0_2350))) (tight_splice (tight_splice cellrow41m157x0_2400 (tight_splice cellrow41m157x0_2450 cellrow41m157x0_2500)) (tight_splice (tight_splice cellrow41m157x0_2550 cellrow41m157x0_2600) (tight_splice cellrow41m157x0_2650 cellrow41m157x0_2700))))))
theorem cforced41m157x0 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S=cset41m157x0.toFinset)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (floor11 : 4≤n.factorization 11) : 157∣n := by
  by_contra no
  have low := low_tight D big (flag:=false) (fun h => by contradiction) no h13 (by decide : 16383/6<2731) shape (by decide +kernel) ctable41m157x0
  apply group_mass_sharp D big shape (by decide : 2≤16383) (fun _ : ℕ => 4) (fun p pm => by by_cases eq : p=11; exact eq ▸ floor11; simpa only [if_neg eq] using rep_exp_lower D pm) cgroups41m157x0 ok41m157x0 low (csmooth41m157x0.map Prod.fst).toFinset (delta:=(167/31250:ℚ))
  · exact cdigits41m157x0 D shape
  · rw [shape];exact ccap41m157x0
  · rw [shape];exact ctotal41m157x0
end FiveNoFive
