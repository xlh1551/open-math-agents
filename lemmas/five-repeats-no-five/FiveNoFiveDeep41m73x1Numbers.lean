import FiveNoFiveDeep41m73x1Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ok41m73x1 : cgroups41m73x1.all (Cell.valid cset41m73x1)=true := by decide +kernel
theorem cdigits41m73x1 : ∀k∈csmooth41m73x1.toFinset,k≠0 ∧ 2*k≤65535+1 ∧ k.primeFactors⊆(insert 2 cset41m73x1.toFinset) := by
  apply known_smooth (m:=269489759889466567723202708702483171722557530038589513844498726170544230813087760462284556772311063606838657024) (insert 2 cset41m73x1.toFinset) (by decide +kernel)
  exact product_basis (insert 2 cset41m73x1.toFinset) (by decide +kernel) 15
theorem ccap41m73x1 : 2*((cgroups41m73x1.length:ℚ)/65535+terminalRatio 65535*(geomTotal (insert 2 cset41m73x1.toFinset)-reciprocal csmooth41m73x1.toFinset))≤(393/62500:ℚ) := by decide +kernel
theorem ctotal41m73x1 : (1+1/(2:ℚ)^25)*repeatCeiling cset41m73x1.toFinset (fun p : ℕ => if p=11 then 2 else 4)*cellProduct cgroups41m73x1<2*(1-(393/62500:ℚ)) := by decide +kernel
end FiveNoFive
