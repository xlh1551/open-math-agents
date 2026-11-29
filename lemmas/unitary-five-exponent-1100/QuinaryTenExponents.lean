import QuinaryWallRange
import QuinaryTailChains
namespace UnitaryQuinarySieve
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)

/-- The ten exponents still compatible with the finite sieve between 2 and 1100,
after the cases giving Wall's number or a contradiction are removed. -/
def residualExponents : List ℕ := [556,764,796,853,907,937,991,1021,1028,1051]

theorem ten_exponents {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (new : n≠146361946186458562560000) (small : n.factorization 5≤1100) :
    n.factorization 5∈residualExponents := by
  have mem := below_1101 h hs small
  have lower := new_example_exponent h hs new
  obtain ⟨hp,_,E⟩ := setup h hs
  have extra : ([604,619,626,674,691,718,727,734,739,757,766,862,908,919,922,932,1006,1009,1018,1039,1042,1046,1084] : List ℕ).all (fun d => decide (n.factorization 5%(2*d)≠d))=true := by
    simp only [List.all_eq_true,decide_eq_true_eq]
    exact Tail.graph_list hp E
  have checked : ∀ i : Fin 1101, (556 ≤ i.val) → (i.val ∈ survivingExponents) →
      ([604,619,626,674,691,718,727,734,739,757,766,862,908,919,922,932,1006,1009,1018,1039,1042,1046,1084] : List ℕ).all (fun d => decide (i.val%(2*d)≠d))=true → i.val∈residualExponents := by decide +kernel
  exact checked ⟨n.factorization 5,by omega⟩ lower mem extra

#print axioms ten_exponents
end UnitaryQuinarySieve
