import Tulipa53Seven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n q d : ℕ} {S : Finset ℕ}

/-- Canterbury's argument at index 13 also works at 19. Both
restricted quotients are prime and would force d = 5f + 2. -/
theorem tul_small (D : Data n S) : ¬13 ∣ padicValNat 2 n ∧ ¬19 ∣ padicValNat 2 n := by
  constructor
  · intro dv
    have seed := arn_restrict (arn_start D) dv
    obtain ⟨_, split, _⟩ := arn_branch D seed (by decide) (by decide)
      (show Nat.Prime 2731 by norm_num)
    omega
  intro dv
  have seed := arn_restrict (arn_start D) dv
  obtain ⟨_, split, _⟩ := arn_branch D seed (by decide) (by decide)
    (show Nat.Prime 174763 by norm_num)
  omega

/-- Every nontrivial divisor of the original dyadic exponent is now
at least 13, without any primality assumption on the divisor. -/
theorem tul_divisor13 (D : Data n S) (seven : ¬7 ∣ padicValNat 2 n)
    (div : d ∣ padicValNat 2 n) (ne : d ≠ 1) : 13 ≤ d ∧ d % 6 = 1 := by
  have res := D.residue
  have odd : ¬2 ∣ d := fun h => (show ¬2 ∣ padicValNat 2 n by omega) (h.trans div)
  have three : ¬3 ∣ d := fun h => (show ¬3 ∣ padicValNat 2 n by omega) (h.trans div)
  have cut : d % 3 ≠ 2 := by
    intro bad
    obtain ⟨p, pr, pd, pm⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 d bad
    have := index_one_mod_six D pr (pd.trans div)
    omega
  have no : d ≠ 7 := by intro eq; subst d; exact seven div
  omega

theorem tul_divisor (D : Data n S) (seven : ¬7 ∣ padicValNat 2 n)
    (div : d ∣ padicValNat 2 n) (ne : d ≠ 1) : 31 ≤ d ∧ d % 6 = 1 := by
  obtain ⟨low, res⟩ := tul_divisor13 D seven div ne
  have skip13 : d ≠ 13 := fun h => (tul_small D).1 (h ▸ div)
  have skip19 : d ≠ 19 := fun h => (tul_small D).2 (h ▸ div)
  have skip5 : ¬5 ∣ d := fun h => no_five_index D (h.trans div)
  omega

theorem tul_test : ∀ r ∈ insert 13567 tgnFixed, ∀ i ∈ List.range (r / 6 + 1),
    13 ≤ 6*i+1 → 6*i+1 ∣ r-1 → ¬r ∣ 2^(6*i+1)+1 := by
  intro r key
  rcases mem_insert.mp key with rfl | prior
  · decide +kernel
  exact tgn_test r prior

/-- The finite order screen applies to every factor of the binary
seed on the fixed list, including the only optional selected key. -/
theorem tul_not_root (D : Data n S) (seven : ¬7 ∣ padicValNat 2 n)
    (key : q ∈ insert 13567 tgnFixed) (pr : q.Prime) (big : 5 ≤ q) :
    ¬q ∣ 2^padicValNat 2 n+1 := by
  intro hit
  let : Fact q.Prime := ⟨pr⟩
  let t := orderOf (-2 : ZMod q)
  have div : t ∣ padicValNat 2 n := index_order (arn_start D).odd hit
  have odd := (arn_start D).odd.of_dvd_nat div
  have power : q ∣ 2^t+1 := by
    have h : (-2 : ZMod q)^t = 1 := pow_orderOf_eq_one _
    rw [odd.neg_pow] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -h
  have ne : t ≠ 1 := by
    intro eq
    rw [eq, pow_one] at power
    have := Nat.le_of_dvd (by decide : 0 < 2+1) power
    omega
  obtain ⟨low, res⟩ := tul_divisor13 D seven div ne
  have nz : (-2 : ZMod q) ≠ 0 := by
    intro h
    have zero : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp zero)
    omega
  have factor : t ∣ q-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have le := Nat.le_of_dvd (show 0 < q-1 by omega) factor
  have test := tul_test q key (t/6) (List.mem_range.mpr (by omega))
  rw [show 6*(t/6)+1 = t by omega] at test
  exact test low factor power

/-- Each forced ordinary binary vertex and each selected key is
supplied by exactly one other ordinary vertex in the same forest. -/
theorem tul_parent (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (key : q ∈ clvForced ∪ lotChosen n S) :
    ∃! r, r ∈ anchorForest n S ∧ q ∣ r+1 := by
  have pool : clvForced ∪ lotChosen n S ⊆ clvForced ∪ insert 13567 tlxU.toFinset := by
    rcases ((trx_complete D large cost).2 at60).2.2 with eq|eq
    · rw [eq]
      exact union_subset_union (Subset.refl _) (subset_insert _ _)
    rw [eq]
  have check : ∀ p ∈ clvForced ∪ insert 13567 tlxU.toFinset,
      5 ≤ p ∧ p ∈ insert 13567 tgnFixed := by decide +kernel
  obtain ⟨big, list⟩ := check q (pool key)
  have qm : q ∈ sourceForest n S 2 := by
    rcases mem_union.mp key with forced|chosen
    · have inF : q ∈ tgnFixed := mem_insert_of_mem
        (mem_insert_of_mem (mem_union.mpr (Or.inl forced)))
      exact (mem_insert.mp (tgn_fixed D large cost at60 inF)).resolve_left (by omega)
    exact mem_of_mem_erase (lot_inside n S chosen)
  have sub : sourceForest n S 2 ⊆ ordinary n S := filter_subset _ _
  obtain ⟨pf, q2, qs⟩ := mem_filter.mp (sub qm)
  have pr := Nat.prime_of_mem_primeFactors pf
  have miss := tul_not_root D (tul_seven D large cost at60) list pr big
  unfold sourceForest at qm
  rw [canopy_seed] at qm
  obtain ⟨r, rm, edge⟩ := (seed_or_parent qm).resolve_left miss
  have dv := edge.2.2
  have three : r ≠ 3 := by
    intro eq
    rw [eq] at dv
    have := Nat.le_of_dvd (by decide : 0 < 3+1) dv
    omega
  have inside : r ∈ anchorForest n S := by
    refine mem_erase.mpr ⟨three, ?_⟩
    unfold sourceForest
    rw [canopy_seed]
    exact rm
  refine ⟨r, ⟨inside, dv⟩, ?_⟩
  rintro p ⟨pm, pd⟩
  have po := sub (mem_of_mem_erase pm)
  by_contra ne
  exact separated D (mem_filter.mp po).1 (mem_filter.mp edge.1).1 ne pr q2 qs
    (arn_shifted_dvd D po pd) (arn_shifted_dvd D edge.1 dv)

theorem tul_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ¬7 ∣ padicValNat 2 n ∧
    (∀ d : ℕ, d ∣ padicValNat 2 n → d ≠ 1 → 31 ≤ d ∧ d % 6 = 1) ∧
    ∀ q ∈ clvForced ∪ lotChosen n S, ∃! r, r ∈ anchorForest n S ∧ q ∣ r+1 := by
  have seven := tul_seven D large cost at60
  exact ⟨seven, fun _ div ne => tul_divisor D seven div ne,
    fun _ key => tul_parent D large cost at60 key⟩

#print axioms tul_small
#print axioms tul_divisor13
#print axioms tul_divisor
#print axioms tul_test
#print axioms tul_not_root
#print axioms tul_parent
#print axioms tul_complete

end FiveSeedForest
