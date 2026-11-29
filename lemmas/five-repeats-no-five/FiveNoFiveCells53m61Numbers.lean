import FiveNoFiveCells53m61Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem ok53m61 : cgroups53m61.all (Cell.valid cset53m61)=true := by decide +kernel
theorem cdigits53m61 : ∀k∈csmooth53m61.toFinset,k≠0 ∧ 2*k≤32767+1 ∧ k.primeFactors⊆(insert 2 cset53m61.toFinset) := by
  apply known_smooth (m:=12674255583436227707318608479571511779071156188404241750969996717111067203430686863906555686118966873633641299968) (insert 2 cset53m61.toFinset) (by decide +kernel)
  exact product_basis (insert 2 cset53m61.toFinset) (by decide +kernel) 15
theorem ccap53m61 : 2*((cgroups53m61.length:ℚ)/32767+terminalRatio 32767*(geomTotal (insert 2 cset53m61.toFinset)-reciprocal csmooth53m61.toFinset))≤(5423/500000:ℚ) := by decide +kernel
theorem ctotal53m61 : (1+1/(2:ℚ)^25)*repeatCeiling cset53m61.toFinset (fun _ : ℕ => 4)*cellProduct cgroups53m61<2*(1-(5423/500000:ℚ)) := by decide +kernel
end FiveNoFive
