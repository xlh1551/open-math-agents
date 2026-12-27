import CynaraRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S L U : Finset ℕ} {b : Bool}

theorem cyn_cost (res : q%6 = 1) : 1 ≤ branchCost q := by
  unfold branchCost
  rw [←Nat.factorization_def _ Nat.prime_two]
  exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) (by omega)

def cynExtra (b : Bool) : Finset ℕ := if b then {11,31,61} else ∅

theorem cyn_cover (n : ℕ) (S L : Finset ℕ) (b : Bool) :
    crdOutside n S \ (cynH S b ∪ L) ⊆ csmW n S b L ∪ cynExtra b := by
  intro q qm
  obtain ⟨mem, miss⟩ := mem_sdiff.mp qm
  have away : q ∉ L := fun h => miss (mem_union.mpr (Or.inr h))
  by_cases extra : q ∈ cynExtra b
  · exact mem_union.mpr (Or.inr extra)
  have keep : q ∉ clvDrop b := by
    cases b <;> simp [clvDrop, cynExtra] at extra ⊢
    exact extra.2
  have out : q ∉ S := by
    intro sm
    apply miss
    apply mem_union.mpr
    left
    cases b
    · exact sm
    simp [cynExtra] at extra
    exact mem_erase.mpr ⟨extra.1, sm⟩
  exact mem_union.mpr (Or.inl (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem, out⟩, away⟩, keep⟩))

/-- At most 52 factors remain outside the high bases and the chosen roots.
When the exponent at 11 is two the three extra factors fit in the reserve. -/
theorem cyn_size (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62) :
    (crdOutside n S \ (cynH S b ∪ L)).card ≤ 52 := by
  let W := csmW n S b L
  have count : W.card ≤ ∑ q ∈ W, branchCost q := calc
    _ = ∑ _q ∈ W, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum fun _ h =>
      cyn_cost (crl_plain D (csm_mem h).1 (csm_mem h).2.1).2.2
  have bound : (∑ q ∈ W, branchCost q) + csmD b ≤ 62 :=
    (cyp_budget D hb roots.1).trans cap
  have extra : (cynExtra b).card + 10 ≤ csmD b := by cases b <;> decide
  apply (card_le_card (cyn_cover n S L b)).trans
  apply (card_union_le W (cynExtra b)).trans
  omega

theorem cyn_small (D : Data n S) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (small : ∀ p ∈ csmW n S b L, p < 58000)
    (qm : q ∈ crdOutside n S \ (cynH S b ∪ L)) :
    crdPower n q ≤ 58000 := by
  rcases mem_union.mp (cyn_cover n S L b qm) with mem|extra
  · rw [(crl_plain D (csm_mem mem).1 (csm_mem mem).2.1).1]
    exact (small _ mem).le
  unfold cynExtra at extra
  split_ifs at extra with on
  · obtain ⟨_, _, _, x61, x31, _⟩ := ctn_chain D (hb.mp on)
    simp only [mem_insert, mem_singleton] at extra
    rcases extra with rfl|rfl|rfl
    · rw [crdPower, ha.mp on]; decide
    · rw [x31]; decide
    rw [x61]; decide
  exact (notMem_empty _ extra).elim

/-- The exact integer product leaves a deficit of at least one after all
small factors have been moved to the coefficients. The remaining factors
are too large to account for even this deficit. -/
theorem cyn_deficit (D : Data n S)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62)
    (sub : U ⊆ crdOutside n S) (ne : U.Nonempty) (few : U.card ≤ 10)
    (count : (crdOutside n S \ U).card ≤ 52)
    (small : ∀ p ∈ crdOutside n S \ U, crdPower n p ≤ 58000)
    (high : ∀ p ∈ U, 2^900 ≤ crdPower n p) : False := by
  let O := crdOutside n S
  let x := crdPower n
  let T := sourceForest n S 2
  let m := padicValNat 2 n+1-charge T 2
  let A := aubOdd S T * ∏ p ∈ O \ U, (x p+1)
  let B := 2^m * ∏ p ∈ O \ U, x p
  have eq : A * (∏ p ∈ U, (x p+1)) = B * ∏ p ∈ U, x p := by
    unfold A B
    rw [mul_assoc, mul_assoc (2^m), prod_sdiff sub, prod_sdiff sub]
    exact (crd_range D).2.2.2
  have pos : 0 < B := Nat.mul_pos (Nat.two_pow_pos m)
    (prod_pos (fun _ pm => crd_pos n (mem_sdiff.mp pm).1))
  have limit : (∏ p ∈ O \ U, x p) ≤ 58000^52 := calc
    _ ≤ ∏ _p ∈ O \ U, (58000:ℕ) := prod_le_prod' small
    _ = 58000^(O \ U).card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) count
  have bound : B ≤ 2^894 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two cap) limit).trans (by decide)
  obtain ⟨q, mem, low⟩ := U.exists_min_image x ne
  obtain ⟨lt, _, gap⟩ := crd_min U x pos mem low eq
  have step : x q+1 ≤ (B-A)*(x q+1) := Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt lt)
  exact (Nat.lt_succ_of_le (high q mem)).not_ge
    (step.trans (gap.trans ((Nat.mul_le_mul few bound).trans (by decide))))

theorem cyn_extra (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : cypdRoots n S b L)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62) :
    ∃ q ∈ csmW n S b L, 58000 ≤ q := by
  by_contra! bad
  have sub : cynH S b ∪ L ⊆ crdOutside n S :=
    union_subset ((cyn_sub S b).trans (crd_cover D)) fun _ h => (roots.1.2 _ h).1
  have ne : (cynH S b ∪ L).Nonempty := by
    have pos : 0 < (cynH S b).card := by rw [cyn_card D]; split <;> decide
    exact (card_pos.mp pos).mono subset_union_left
  have few : (cynH S b ∪ L).card ≤ 10 := by
    apply (card_union_le _ _).trans
    rw [cyn_card D, roots.1.1]
    split <;> decide
  exact cyn_deficit D cap sub ne few (cyn_size D hb roots cap)
    (fun _ h => cyn_small D ha hb bad h) (cyn_height D large hb roots bad)

#print axioms cyn_cost
#print axioms cyn_cover
#print axioms cyn_size
#print axioms cyn_small
#print axioms cyn_deficit
#print axioms cyn_extra

end FiveSeedForest
