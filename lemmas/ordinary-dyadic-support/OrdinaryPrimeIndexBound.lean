import OrdinaryPrimeIndex
import OrdinaryFibreFloor
namespace OrdinaryDyadicSupport
open Finset OrdinaryDyadicReference.Fixed257CanonicalFibre

/-- Each sufficiently large prime-index fibre in the 257 branch reaches a
bounded ordinary vertex. The bound is independent of its number of vertices. -/
theorem prime_index_witness {n l E : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (eE : n.factorization 257≤E) (pr : l.Prime) (div : l∣padicValNat 2 n/8)
    (away : l≠257) (large : denominator E≤2^(8*l)) :
    ∃p∈descendants (ordinary n 257) (primeFactor l),p≤2^(cutoff E)+1 := by
  classical
  let T := descendants (ordinary n 257) (primeFactor l)
  have sub : T⊆ordinary n 257 := filter_subset _ _
  have ce := (charge_count hn sole (by norm_num : Nat.Prime 257) (by decide)).trans eE
  have ve := (valuation_capacity hn sole (by norm_num : Nat.Prime 257) (by decide) sub).trans eE
  exact small_descendant (actual hn sole) ce sub ve large (actual_fibre_identity hn sole ha pr div away)

#print axioms prime_index_witness
end OrdinaryDyadicSupport
