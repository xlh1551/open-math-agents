import FiveNoFiveCells41m43Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ok41m43 : cgroups41m43.all (Cell.valid cset41m43)=true := by decide +kernel
theorem cdigits41m43 : ∀k∈csmooth41m43.toFinset,k≠0 ∧ 2*k≤32767+1 ∧ k.primeFactors⊆(insert 2 cset41m43.toFinset) := by
  apply known_smooth (m:=269489759889466567723202708702483171722557530038589513844498726170544230813087760462284556772311063606838657024) (insert 2 cset41m43.toFinset) (by decide +kernel)
  exact product_basis (insert 2 cset41m43.toFinset) (by decide +kernel) 15
theorem ccap41m43 : 2*((cgroups41m43.length:ℚ)/32767+terminalRatio 32767*(geomTotal (insert 2 cset41m43.toFinset)-reciprocal csmooth41m43.toFinset))≤(5307/500000:ℚ) := by decide +kernel
theorem ctotal41m43 : (1+1/(2:ℚ)^25)*repeatCeiling cset41m43.toFinset (fun p : ℕ => if p=11 then 2 else 4)*cellProduct cgroups41m43<2*(1-(5307/500000:ℚ)) := by decide +kernel
end FiveNoFive
