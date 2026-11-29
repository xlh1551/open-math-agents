import FiveNoFiveCells41m61Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ok41m61 : cgroups41m61.all (Cell.valid cset41m61)=true := by decide +kernel
theorem cdigits41m61 : ∀k∈csmooth41m61.toFinset,k≠0 ∧ 2*k≤32767+1 ∧ k.primeFactors⊆(insert 2 cset41m61.toFinset) := by
  apply known_smooth (m:=269489759889466567723202708702483171722557530038589513844498726170544230813087760462284556772311063606838657024) (insert 2 cset41m61.toFinset) (by decide +kernel)
  exact product_basis (insert 2 cset41m61.toFinset) (by decide +kernel) 15
theorem ccap41m61 : 2*((cgroups41m61.length:ℚ)/32767+terminalRatio 32767*(geomTotal (insert 2 cset41m61.toFinset)-reciprocal csmooth41m61.toFinset))≤(671/62500:ℚ) := by decide +kernel
theorem ctotal41m61 : (1+1/(2:ℚ)^25)*repeatCeiling cset41m61.toFinset (fun _ : ℕ => 4)*cellProduct cgroups41m61<2*(1-(671/62500:ℚ)) := by decide +kernel
end FiveNoFive
