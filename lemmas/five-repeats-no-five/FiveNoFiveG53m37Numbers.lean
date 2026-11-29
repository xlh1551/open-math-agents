import FiveNoFiveG53m37Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem digits53m37 : ∀k∈smooth53m37.toFinset,k≠0 ∧ 2*k≤32767+1 ∧ k.primeFactors⊆(insert 2 set53m37.toFinset) := by
  apply known_smooth (m:=12674255583436227707318608479571511779071156188404241750969996717111067203430686863906555686118966873633641299968) (insert 2 set53m37.toFinset) (by decide +kernel)
  exact product_basis (insert 2 set53m37.toFinset) (by decide +kernel) 15
theorem cap53m37 : 2*((keep53m37.toFinset.card:ℚ)/32767+terminalRatio 32767*(geomTotal (insert 2 set53m37.toFinset)-reciprocal smooth53m37.toFinset))≤1/66 := by decide +kernel
theorem total53m37 : (1+1/(2:ℚ)^25)*repeatedBound set53m37.toFinset*abundance keep53m37.toFinset<2*(1-1/66) := by decide +kernel
end FiveNoFive
