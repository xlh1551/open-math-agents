import FiveNoFiveDeep53m67x0Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ok53m67x0 : cgroups53m67x0.all (Cell.valid cset53m67x0)=true := by decide +kernel
theorem cdigits53m67x0 : ∀k∈csmooth53m67x0.toFinset,k≠0 ∧ 2*k≤32767+1 ∧ k.primeFactors⊆(insert 2 cset53m67x0.toFinset) := by
  apply known_smooth (m:=12674255583436227707318608479571511779071156188404241750969996717111067203430686863906555686118966873633641299968) (insert 2 cset53m67x0.toFinset) (by decide +kernel)
  exact product_basis (insert 2 cset53m67x0.toFinset) (by decide +kernel) 15
theorem ccap53m67x0 : 2*((cgroups53m67x0.length:ℚ)/32767+terminalRatio 32767*(geomTotal (insert 2 cset53m67x0.toFinset)-reciprocal csmooth53m67x0.toFinset))≤(2681/250000:ℚ) := by decide +kernel
theorem ctotal53m67x0 : (1+1/(2:ℚ)^25)*repeatCeiling cset53m67x0.toFinset (fun _ : ℕ => 4)*cellProduct cgroups53m67x0<2*(1-(2681/250000:ℚ)) := by decide +kernel
end FiveNoFive
