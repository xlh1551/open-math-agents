import FiveNoFiveG53m31Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem digits53m31 : ∀k∈smooth53m31.toFinset,k≠0 ∧ 2*k≤16383+1 ∧ k.primeFactors⊆(insert 2 set53m31.toFinset) := by
  apply known_smooth (m:=12674255583436227707318608479571511779071156188404241750969996717111067203430686863906555686118966873633641299968) (insert 2 set53m31.toFinset) (by decide +kernel)
  exact product_basis (insert 2 set53m31.toFinset) (by decide +kernel) 15
theorem cap53m31 : 2*((keep53m31.toFinset.card:ℚ)/16383+terminalRatio 16383*(geomTotal (insert 2 set53m31.toFinset)-reciprocal smooth53m31.toFinset))≤1/44 := by decide +kernel
theorem total53m31 : (1+1/(2:ℚ)^25)*repeatedBound set53m31.toFinset*abundance keep53m31.toFinset<2*(1-1/44) := by decide +kernel
end FiveNoFive
