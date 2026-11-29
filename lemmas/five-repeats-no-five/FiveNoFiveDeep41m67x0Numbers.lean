import FiveNoFiveDeep41m67x0Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ok41m67x0 : cgroups41m67x0.all (Cell.valid cset41m67x0)=true := by decide +kernel
theorem cdigits41m67x0 : ∀k∈csmooth41m67x0.toFinset,k≠0 ∧ 2*k≤32767+1 ∧ k.primeFactors⊆(insert 2 cset41m67x0.toFinset) := by
  apply known_smooth (m:=269489759889466567723202708702483171722557530038589513844498726170544230813087760462284556772311063606838657024) (insert 2 cset41m67x0.toFinset) (by decide +kernel)
  exact product_basis (insert 2 cset41m67x0.toFinset) (by decide +kernel) 15
theorem ccap41m67x0 : 2*((cgroups41m67x0.length:ℚ)/32767+terminalRatio 32767*(geomTotal (insert 2 cset41m67x0.toFinset)-reciprocal csmooth41m67x0.toFinset))≤(5307/500000:ℚ) := by decide +kernel
theorem ctotal41m67x0 : (1+1/(2:ℚ)^25)*repeatCeiling cset41m67x0.toFinset (fun _ : ℕ => 4)*cellProduct cgroups41m67x0<2*(1-(5307/500000:ℚ)) := by decide +kernel
end FiveNoFive
