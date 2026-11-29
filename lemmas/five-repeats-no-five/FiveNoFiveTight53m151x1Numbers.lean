import FiveNoFiveTight53m151x1Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ok53m151x1 : cgroups53m151x1.all (Cell.valid cset53m151x1)=true := by decide +kernel
theorem cdigits53m151x1 {n : ℕ} {S : Finset ℕ} (D : Data n S) (set : S=cset53m151x1.toFinset) :
    ∀k∈(csmooth53m151x1.map Prod.fst).toFinset,k≠0 ∧ (2*k≤32767+1 ∨ 2*k-1∉ordinary n S) ∧ k.primeFactors⊆insert 2 S := by
  apply known_excluded (m:=295503943483105188000720298615880169460868359180879983681203292018579541682861332884291395913852378953588506991271300244706122056244449051208267595776) D csmooth53m151x1 (by decide +kernel)
  rw [set];exact product_basis (insert 2 cset53m151x1.toFinset) (by decide +kernel) 20
theorem crecip53m151x1 : reciprocal (csmooth53m151x1.map Prod.fst).toFinset=(343557570158682301251373853781851/134921857338233555594316425986048:ℚ) := by
  rw [reciprocal_increasing _ (by decide +kernel : (csmooth53m151x1.map Prod.fst).IsChain (· < ·))]
  decide +kernel
theorem ccap53m151x1 : 2*(((terminalEntries cgroups53m151x1).length:ℚ)/32767+terminalRatio 32767*(geomTotal (insert 2 cset53m151x1.toFinset)-reciprocal (csmooth53m151x1.map Prod.fst).toFinset))≤(1483/500000:ℚ) := by rw [crecip53m151x1];decide +kernel
theorem ctotal53m151x1 : (1+1/(2:ℚ)^25)*repeatCeiling cset53m151x1.toFinset (fun p : ℕ => if p=11 then 2 else 4)*cellProduct cgroups53m151x1<2*(1-(1483/500000:ℚ)) := by decide +kernel
end FiveNoFive
