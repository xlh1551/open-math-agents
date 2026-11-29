import FiveNoFiveDeep53m73x0Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ok53m73x0 : cgroups53m73x0.all (Cell.valid cset53m73x0)=true := by decide +kernel
theorem cdigits53m73x0 : ∀k∈csmooth53m73x0.toFinset,k≠0 ∧ 2*k≤65535+1 ∧ k.primeFactors⊆(insert 2 cset53m73x0.toFinset) := by
  apply known_smooth (m:=12674255583436227707318608479571511779071156188404241750969996717111067203430686863906555686118966873633641299968) (insert 2 cset53m73x0.toFinset) (by decide +kernel)
  exact product_basis (insert 2 cset53m73x0.toFinset) (by decide +kernel) 15
theorem ccap53m73x0 : 2*((cgroups53m73x0.length:ℚ)/65535+terminalRatio 65535*(geomTotal (insert 2 cset53m73x0.toFinset)-reciprocal csmooth53m73x0.toFinset))≤(3269/500000:ℚ) := by decide +kernel
theorem ctotal53m73x0 : (1+1/(2:ℚ)^25)*repeatCeiling cset53m73x0.toFinset (fun _ : ℕ => 4)*cellProduct cgroups53m73x0<2*(1-(3269/500000:ℚ)) := by decide +kernel
end FiveNoFive
