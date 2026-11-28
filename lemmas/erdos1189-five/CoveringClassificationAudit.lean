import CoveringClassification
open Erdos1189 Erdos1189.Enumeration
example (M : Finset ℕ) (h : M.card = 5) :
  IsCoveringSet M ↔ M = {2,3,4,6,12} := classify_five M h
example : irreducibleCount 5 = 1 := irreducible_count_five
example : largestModulus 5 = {12} := largestModulus_five
example : maxReciprocalSum 5 = 4/3 := maxReciprocalSum_five
#print axioms certifiedCount
#print axioms choose_upper
#print axioms at_least_five
#print axioms classify_five
#print axioms irreducible_count_five
#print axioms irreducible_count_below_five
#print axioms largestModulus_five
#print axioms maxReciprocalSum_five
example : Monotone irreducibleCount := irreducibleCount_monotone
#print axioms irreducibleCount_monotone
#print axioms exists_iff_at_least_five
