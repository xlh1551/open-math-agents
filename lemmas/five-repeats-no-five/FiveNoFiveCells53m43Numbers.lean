import FiveNoFiveCells53m43Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ok53m43 : cgroups53m43.all (Cell.valid cset53m43)=true := by decide +kernel
theorem cdigits53m43 : ∀k∈csmooth53m43.toFinset,k≠0 ∧ 2*k≤32767+1 ∧ k.primeFactors⊆(insert 2 cset53m43.toFinset) := by
  apply known_smooth (m:=12674255583436227707318608479571511779071156188404241750969996717111067203430686863906555686118966873633641299968) (insert 2 cset53m43.toFinset) (by decide +kernel)
  exact product_basis (insert 2 cset53m43.toFinset) (by decide +kernel) 15
theorem ccap53m43 : 2*((cgroups53m43.length:ℚ)/32767+terminalRatio 32767*(geomTotal (insert 2 cset53m43.toFinset)-reciprocal csmooth53m43.toFinset))≤(2681/250000:ℚ) := by decide +kernel
theorem ctotal53m43 : (1+1/(2:ℚ)^25)*repeatCeiling cset53m43.toFinset (fun p : ℕ => if p=11 then 2 else 4)*cellProduct cgroups53m43<2*(1-(2681/250000:ℚ)) := by decide +kernel
end FiveNoFive
