import FiveNoFiveTight53m103x1Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ok53m103x1 : cgroups53m103x1.all (Cell.valid cset53m103x1)=true := by decide +kernel
theorem cdigits53m103x1 {n : ℕ} {S : Finset ℕ} (D : Data n S) (set : S=cset53m103x1.toFinset) :
    ∀k∈(csmooth53m103x1.map Prod.fst).toFinset,k≠0 ∧ (2*k≤16383+1 ∨ 2*k-1∉ordinary n S) ∧ k.primeFactors⊆insert 2 S := by
  apply known_excluded (m:=295503943483105188000720298615880169460868359180879983681203292018579541682861332884291395913852378953588506991271300244706122056244449051208267595776) D csmooth53m103x1 (by decide +kernel)
  rw [set];exact product_basis (insert 2 cset53m103x1.toFinset) (by decide +kernel) 20
theorem crecip53m103x1 : reciprocal (csmooth53m103x1.map Prod.fst).toFinset=(343505727429118517123980430749531/134921857338233555594316425986048:ℚ) := by
  rw [reciprocal_increasing _ (by decide +kernel : (csmooth53m103x1.map Prod.fst).IsChain (· < ·))]
  decide +kernel
theorem ccap53m103x1 : 2*(((terminalEntries cgroups53m103x1).length:ℚ)/16383+terminalRatio 16383*(geomTotal (insert 2 cset53m103x1.toFinset)-reciprocal (csmooth53m103x1.map Prod.fst).toFinset))≤(2621/500000:ℚ) := by rw [crecip53m103x1];decide +kernel
theorem ctotal53m103x1 : (1+1/(2:ℚ)^25)*repeatCeiling cset53m103x1.toFinset (fun p : ℕ => if p=11 then 2 else 4)*cellProduct cgroups53m103x1<2*(1-(2621/500000:ℚ)) := by decide +kernel
end FiveNoFive
