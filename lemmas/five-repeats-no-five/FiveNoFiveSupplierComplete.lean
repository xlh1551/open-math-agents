import Five53Complete
import FiveNoFiveSupplierSize

namespace FiveNoFive

theorem large_supplier_of_373 {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n) (e : n.factorization 11 = 2) :
    ∃! p, p ∈ ordinary n S ∧ 373 ∣ p + 1 ∧ 14173 ≤ p := by
  obtain ⟨_, dv, _⟩ := second_supplier_is_373 D big h13 e
  have mem : 373 ∈ ordinary n S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨by norm_num1,dv,D.perfect.2.ne'⟩,by decide,outside_actual D (by decide)⟩
  obtain ⟨p, ⟨pm, hit⟩, uniq⟩ := unique_source_of_nonsquare D big h13 (Or.inr e) mem
    (by decide) (Or.inl (by decide))
  exact ⟨p, ⟨pm, hit, supplier373_lower D big h13 pm hit⟩, fun _ h => uniq _ ⟨h.1, h.2.1⟩⟩

end FiveNoFive
#print axioms FiveNoFive.large_supplier_of_373
