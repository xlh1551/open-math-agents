import FiveNoFiveClique
namespace FiveNoFive
open Finset
theorem group_mass {n t : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    {s : List ℕ} (set : S=s.toFinset) (tp : 2≤t) (e : ℕ → ℕ) (floor : ∀p∈S,e p≤n.factorization p) (cs : List Cell)
    (ok : cs.all (Cell.valid s)=true) (cover : small (ordinary n S) t⊆(cs.flatMap Cell.entries).toFinset)
    (K : Finset ℕ) (known : ∀k∈K,k≠0 ∧ 2*k≤t+1 ∧ k.primeFactors⊆insert 2 S)
    {delta : ℚ} (cap : 2*((cs.length:ℚ)/t+terminalRatio t*(geomTotal (insert 2 S)-reciprocal K))≤delta)
    (numeric : (1+1/(2:ℚ)^25)*repeatCeiling S e*cellProduct cs<2*(1-delta)) : False := by
  let P := ordinary n S
  let A := small P t
  have bounds := grouped_bounds D set cs ok A (filter_subset ..) cover
  have evenShift (p : ℕ) (pm : p∈P) : 2∣p+1 := by
    obtain ⟨mem,p2,_⟩ := Finset.mem_filter.mp pm
    exact even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors mem).odd_of_ne_two p2).add_one
  have hi := high_reciprocal (actual_forest D) evenShift tp K A known (Finset.Subset.refl A)
  have rat : (A.card:ℚ)≤cs.length := by exact_mod_cast bounds.1
  have d := div_le_div_of_nonneg_right rat (by positivity : (0:ℚ)≤t)
  exact bound_from_mass D big e floor (le_trans hi (le_trans (by linarith only [d]) cap)) bounds.2 numeric
theorem floor_if_no61 {n p : ℕ} {S : Finset ℕ} (D : Data n S) (no61 : ¬61∣n) (pm : p∈S) :
    4≤n.factorization p := by
  have lower := rep_exp_lower D pm
  by_cases eq : p=11
  · subst p
    change 2≤n.factorization 11 at lower
    have even := all_repeated_even D pm
    by_contra! lt
    have ex : n.factorization 11=2*1 := by omega
    exact no61 (odd_layer D (mem_of_repeated D pm) (by norm_num1 : Nat.Prime 61) (by decide)
      (by decide : 61∣11^2+1) ex (by decide : Odd 1))
  · simpa only [if_neg eq] using lower
end FiveNoFive
