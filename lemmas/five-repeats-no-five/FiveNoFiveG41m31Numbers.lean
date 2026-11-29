import FiveNoFiveG41m31Data
namespace FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem digits41m31 : ∀k∈smooth41m31.toFinset,k≠0 ∧ 2*k≤16383+1 ∧ k.primeFactors⊆(insert 2 set41m31.toFinset) := by
  apply known_smooth (m:=269489759889466567723202708702483171722557530038589513844498726170544230813087760462284556772311063606838657024) (insert 2 set41m31.toFinset) (by decide +kernel)
  exact product_basis (insert 2 set41m31.toFinset) (by decide +kernel) 15
theorem cap41m31 : 2*((keep41m31.toFinset.card:ℚ)/16383+terminalRatio 16383*(geomTotal (insert 2 set41m31.toFinset)-reciprocal smooth41m31.toFinset))≤1/44 := by decide +kernel
theorem total41m31 : (1+1/(2:ℚ)^25)*repeatedBound set41m31.toFinset*abundance keep41m31.toFinset<2*(1-1/44) := by decide +kernel
end FiveNoFive
