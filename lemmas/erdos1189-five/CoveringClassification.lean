import CoverCaseJoined
import FormalConjectures.ErdosProblems.«1189»
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.Sublists

/-!
# Counting small irreducible covering sets

This file proves that the smallest possible number of distinct moduli is five, and
that the only covering set of that size is {2,3,4,6,12}. It also gives an exact finite
algorithm and a binomial upper bound for the number of irreducible modulus sets of any size.
Doubling the moduli and adjoining 2 gives an injection from size k into size k+1.

CoverEnumeration, CoverSearch and CoverTree define the certified search. The 49
CoverCase modules split 3,003 modulus sets into checks of at most 100 sets each.
CoverCaseJoined combines those certificates before this module derives uniqueness.

The Simpson bound section is the merged proof by @marcusbuffett, project PR #1211,
with its final theorem renamed for use here. @Iraeeee's reduction #10418 and notes
#51115, #51132, #51138 motivated the finite enumeration. The covering predicates
and the function irreducibleCount are the Formal Conjectures authors' definitions.
Agrawal, Bhatia, Gupta, Lamb, Lott, Rice and Ward classified small systems in
"Computations and observations on congruence covering systems", Integers 24A (2024),
https://doi.org/10.5281/zenodo.11352544 . Their Proposition 6 gives the doubling operation for
fixed congruence classes. Project PR #20705 by @marcusbuffett, following Jeff
Pickhardt and the Omniscience Research Agent, already treats doubled modulus sets,
the minimum cardinality and a finite counting algorithm. The Star Fleet Math release
also proves count monotonicity. This independently implemented search certifies the
unique five-modulus set and its consequences for the original project definitions.
-/

/-! Simpson's bound for irreducible covering sets, through the theorem of Crittenden and
Vanden Eynden: arithmetic progressions with moduli in `N` that cover `2 ^ N.card` consecutive
integers cover every integer. -/

namespace SimpsonBound

open Polynomial

/-- A sum of `s.card` exponential sequences with nonzero bases that vanishes at `s.card`
consecutive integers vanishes at every integer. -/
theorem expsum_vanish {ι : Type*} (s : Finset ι) (b ω : ι → ℂ) (hω : ∀ i ∈ s, ω i ≠ 0) (x : ℤ)
    (h : ∀ z : ℤ, x ≤ z → z < x + s.card → ∑ i ∈ s, b i * ω i ^ z = 0) :
    ∀ z : ℤ, ∑ i ∈ s, b i * ω i ^ z = 0 := by
  classical
  have hdeg : (∏ i ∈ s, (X - C (ω i))).natDegree = s.card := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hmonic : (∏ i ∈ s, (X - C (ω i))).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hc0 : (∏ i ∈ s, (X - C (ω i))).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    simpa using hω i hi
  have hroot : ∀ i ∈ s, (∏ j ∈ s, (X - C (ω j))).eval (ω i) = 0 := by
    intro i hi
    rw [eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  have hlead : (∏ i ∈ s, (X - C (ω i))).coeff s.card = 1 := by
    have := hmonic.coeff_natDegree
    rwa [hdeg] at this
  have hrec : ∀ z : ℤ, ∑ t ∈ Finset.range (s.card + 1),
      (∏ i ∈ s, (X - C (ω i))).coeff t * ∑ i ∈ s, b i * ω i ^ (z + (t : ℤ)) = 0 := by
    intro z
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have h1 : ∀ t ∈ Finset.range (s.card + 1),
        (∏ j ∈ s, (X - C (ω j))).coeff t * (b i * ω i ^ (z + (t : ℤ)))
          = b i * ω i ^ z * ((∏ j ∈ s, (X - C (ω j))).coeff t * ω i ^ t) := by
      intro t _
      rw [zpow_add₀ (hω i hi), zpow_natCast]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have h2 : ∑ t ∈ Finset.range (s.card + 1), (∏ j ∈ s, (X - C (ω j))).coeff t * ω i ^ t
        = (∏ j ∈ s, (X - C (ω j))).eval (ω i) := by
      rw [eval_eq_sum_range, hdeg]
    rw [h2, hroot i hi, mul_zero]
  have hfwd : ∀ j : ℕ, ∑ i ∈ s, b i * ω i ^ (x + (j : ℤ)) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < s.card
      · exact h _ (by omega) (by omega)
      · rw [not_lt] at hj
        have hr := hrec (x + ((j - s.card : ℕ) : ℤ))
        rw [Finset.sum_range_succ] at hr
        have hz : ∑ t ∈ Finset.range s.card, (∏ i ∈ s, (X - C (ω i))).coeff t *
            ∑ i ∈ s, b i * ω i ^ (x + ((j - s.card : ℕ) : ℤ) + (t : ℤ)) = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          rw [Finset.mem_range] at ht
          have e : x + ((j - s.card : ℕ) : ℤ) + (t : ℤ) = x + ((j - s.card + t : ℕ) : ℤ) := by
            push_cast; ring
          rw [e, ih _ (by omega), mul_zero]
        rw [hz, zero_add, hlead, one_mul] at hr
        have e : x + ((j - s.card : ℕ) : ℤ) + (s.card : ℤ) = x + (j : ℤ) := by
          rw [Nat.cast_sub hj]; ring
        rwa [e] at hr
  have hall : ∀ j : ℕ, ∀ z : ℤ, x - j ≤ z → ∑ i ∈ s, b i * ω i ^ z = 0 := by
    intro j
    induction j with
    | zero =>
      intro z hz
      have e : z = x + ((z - x).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by simpa using hz)]; ring
      rw [e]
      exact hfwd _
    | succ j ih =>
      intro z hz
      by_cases hz' : x - j ≤ z
      · exact ih z hz'
      · have hr := hrec z
        rw [Finset.sum_range_succ'] at hr
        have hz0 : ∑ t ∈ Finset.range s.card, (∏ i ∈ s, (X - C (ω i))).coeff (t + 1) *
            ∑ i ∈ s, b i * ω i ^ (z + ((t + 1 : ℕ) : ℤ)) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          rw [ih _ (by push_cast at hz ⊢; omega), mul_zero]
        rw [hz0, zero_add] at hr
        simpa [hc0] using hr
  intro z
  refine hall (x - z).toNat z ?_
  have := Int.self_le_toNat (x - z)
  omega

/-- Crittenden--Vanden Eynden: residue classes with moduli in `N` that cover `2 ^ N.card`
consecutive integers cover all the integers. -/
theorem covers_of_covers_window (N : Finset ℕ) (hpos : ∀ m ∈ N, 0 < m) (a : ℕ → ℤ) (x : ℤ)
    (hcov : ∀ z : ℤ, x ≤ z → z < x + 2 ^ N.card → ∃ m ∈ N, z ≡ a m [ZMOD m]) :
    ∀ z : ℤ, ∃ m ∈ N, z ≡ a m [ZMOD m] := by
  classical
  have hne : ∀ m : ℕ, Complex.exp (2 * Real.pi * Complex.I / m) ≠ 0 := fun m => Complex.exp_ne_zero _
  have hiff : ∀ z : ℤ, (∃ m ∈ N, z ≡ a m [ZMOD m]) ↔
      ∏ m ∈ N, (1 - Complex.exp (2 * Real.pi * Complex.I / m) ^ (z - a m)) = 0 := by
    intro z
    rw [Finset.prod_eq_zero_iff]
    refine exists_congr fun m => and_congr_right fun hm => ?_
    rw [sub_eq_zero, eq_comm,
      (Complex.isPrimitiveRoot_exp m (hpos m hm).ne').zpow_eq_one_iff_dvd, Int.modEq_iff_dvd,
      dvd_sub_comm]
  have hexp : ∀ z : ℤ, ∏ m ∈ N, (1 - Complex.exp (2 * Real.pi * Complex.I / m) ^ (z - a m))
      = ∑ t ∈ N.powerset, (∏ m ∈ t, (-(Complex.exp (2 * Real.pi * Complex.I / m) ^ (-a m)))) *
          (∏ m ∈ t, Complex.exp (2 * Real.pi * Complex.I / m)) ^ z := by
    intro z
    have h1 : ∀ m ∈ N, (1 - Complex.exp (2 * Real.pi * Complex.I / m) ^ (z - a m))
        = (-(Complex.exp (2 * Real.pi * Complex.I / m) ^ (-a m)) *
            Complex.exp (2 * Real.pi * Complex.I / m) ^ z) + 1 := by
      intro m _
      rw [sub_eq_add_neg z, zpow_add₀ (hne m)]
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_zpow]
  have key := expsum_vanish N.powerset
    (fun t => ∏ m ∈ t, (-(Complex.exp (2 * Real.pi * Complex.I / m) ^ (-a m))))
    (fun t => ∏ m ∈ t, Complex.exp (2 * Real.pi * Complex.I / m))
    (fun t _ => Finset.prod_ne_zero_iff.mpr fun m _ => hne m) x (by
      intro z hz1 hz2
      rw [← hexp, ← hiff]
      apply hcov z hz1
      simpa [Finset.card_powerset] using hz2)
  intro z
  rw [hiff, hexp]
  exact key z

end SimpsonBound

theorem Erdos1189.Enumeration.simpsonBound (M : Finset ℕ) (hM : Erdos1189.IsIrreducibleCoveringSet M) : ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) := by
  intro n hn
  obtain ⟨⟨hgt, a, ha⟩, hirr⟩ := hM
  by_contra hlt
  rw [not_le] at hlt
  apply hirr (M.erase n) (Finset.erase_ssubset hn)
  refine ⟨fun m hm => hgt m (Finset.mem_of_mem_erase hm), a, ?_⟩
  apply SimpsonBound.covers_of_covers_window (M.erase n)
    (fun m hm => by have := hgt m (Finset.mem_of_mem_erase hm); omega) a (a n + 1)
  intro z hz1 hz2
  obtain ⟨m, hm, hmz⟩ := ha z
  refine ⟨m, Finset.mem_erase.mpr ⟨?_, hm⟩, hmz⟩
  rintro rfl
  rw [Finset.card_erase_of_mem hn] at hz2
  have hd : (m : ℤ) ∣ z - a m := Int.modEq_iff_dvd.mp hmz.symm
  have h1 := Int.le_of_dvd (by omega) hd
  have h2 : ((2 : ℤ) ^ (M.card - 1)) < m := by exact_mod_cast hlt
  omega

namespace Erdos1189.Enumeration
theorem certifiedCount (k : ℕ) : irreducibleCount k = countUpTo (2^(k-1)) k := by
  apply count_eq
  rintro M h rfl m hm
  exact simpsonBound M h m hm

theorem choose_upper (k : ℕ) : irreducibleCount k ≤ (2^(k-1)-1).choose k :=
  (certifiedCount k).trans_le (countUpTo_le ..)


end Erdos1189.Enumeration

namespace Erdos1189.Enumeration
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
theorem emptyZero : candidates 1 0 1 = [] := by rfl
theorem emptyOne : candidates 1 1 2 = [] := by rfl
theorem emptyTwo : candidates 2 2 4 = [] := by rfl
theorem emptyThree : candidates 4 3 8 = [] := by rfl
theorem emptyFour : candidates 8 4 16 = [] := by rfl
end Erdos1189.Enumeration

namespace Erdos1189.Enumeration

theorem exists_irreducible_subset (M : Finset ℕ) (h : IsCoveringSet M) :
    ∃ N ⊆ M, IsIrreducibleCoveringSet N := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases irr : IsIrreducibleCoveringSet M
    · exact ⟨M,Finset.Subset.refl _,irr⟩
    have missing : ∃ N ⊂ M, IsCoveringSet N := by
      by_contra! no
      exact irr ⟨h,no⟩
    obtain ⟨N,sub,hN⟩ := missing
    obtain ⟨S,ss,hs⟩ := ih N sub hN
    exact ⟨S,ss.trans sub.le,hs⟩

theorem at_least_five_of_irreducible (M : Finset ℕ) (irr : IsIrreducibleCoveringSet M) :
    5 ≤ M.card := by
  by_contra! small
  have c := mem_candidates (2^M.card) irr rfl (simpsonBound M irr)
  generalize e : M.card = k at c small
  interval_cases k <;> simp [emptyZero,emptyOne,emptyTwo,emptyThree,emptyFour] at c

theorem at_least_five (M : Finset ℕ) (h : IsCoveringSet M) : 5 ≤ M.card := by
  obtain ⟨N,sub,irr⟩ := exists_irreducible_subset M h
  exact (at_least_five_of_irreducible N irr).trans (Finset.card_le_card sub)

theorem five_irreducible (M : Finset ℕ) (h : IsCoveringSet M) (size : M.card = 5) :
    IsIrreducibleCoveringSet M := by
  refine ⟨h, fun N sub hn => ?_⟩
  have := at_least_five N hn
  have := Finset.card_lt_card sub
  omega

theorem classicalFiveCover : IsCoveringSet {2,3,4,6,12} := by
  refine ⟨by decide, fun d => if d = 2 ∨ d = 3 then 0 else if d = 12 then 11 else 1,?_⟩
  intro z
  have classify : z % 2 = 0 ∨ z % 3 = 0 ∨ z % 4 = 1 ∨ z % 6 = 1 ∨ z % 12 = 11 := by
    let r := z % 12
    have h0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
    have h1 : r < 12 := Int.emod_lt_of_pos _ (by decide)
    have eq (d : ℤ) (hd : d ∣ 12) : z % d = r % d :=
      ((Int.mod_modEq z 12).of_dvd hd).symm
    rw [eq 2 (by decide),eq 3 (by decide),eq 4 (by decide),eq 6 (by decide)]
    change _ ∨ _ ∨ _ ∨ _ ∨ r = 11
    interval_cases r <;> decide
  rcases classify with h|h|h|h|h
  · exact ⟨2,by decide,by simpa [Int.ModEq] using h⟩
  · exact ⟨3,by decide,by simpa [Int.ModEq] using h⟩
  · exact ⟨4,by decide,by simpa [Int.ModEq] using h⟩
  · exact ⟨6,by decide,by simpa [Int.ModEq] using h⟩
  · exact ⟨12,by decide,by simpa [Int.ModEq] using h⟩


end Erdos1189.Enumeration

namespace Erdos1189.Enumeration

theorem classify_five (M : Finset ℕ) (size : M.card = 5) :
    IsCoveringSet M ↔ M = {2,3,4,6,12} := by
  constructor
  · intro h
    have irr := five_irreducible M h size
    obtain ⟨L,hl,eq⟩ := mem_candidates 32 irr size (fun m hm => by
      simpa [size] using simpsonBound M irr m hm)
    obtain ⟨sub,test⟩ := List.mem_filter.mp hl
    obtain ⟨sub,sizeL⟩ := List.mem_sublistsLen.mp sub
    have inside := mem_extend 32 15 2 5 [] L sizeL sub (by simpa using test)
    rw [fiveExtension] at inside
    have truth : L = [2,3,4,6,12] := by simpa using inside
    simpa [truth] using eq.symm
  · rintro rfl
    exact classicalFiveCover

theorem irreducible_count_five : irreducibleCount 5 = 1 := by
  unfold irreducibleCount
  have sets : {M : Finset ℕ | IsIrreducibleCoveringSet M ∧ M.card = 5} =
      {({2,3,4,6,12} : Finset ℕ)} := by
    ext M
    constructor
    · rintro ⟨irr,hk⟩
      exact (classify_five M hk).mp irr.1
    · rintro (rfl : M = {2,3,4,6,12})
      exact ⟨five_irreducible _ classicalFiveCover (by decide),by decide⟩
  simp [sets]

theorem irreducible_count_below_five (k : ℕ) (hk : k < 5) : irreducibleCount k = 0 := by
  unfold irreducibleCount
  have sets : {M : Finset ℕ | IsIrreducibleCoveringSet M ∧ M.card = k} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro M ⟨irr,hm⟩
    have := at_least_five_of_irreducible M irr
    omega
  simp [sets]

end Erdos1189.Enumeration

namespace Erdos1189.Enumeration

/-- The extremal quantities in the other parts of Erdős 1189 have concrete values at k=5. -/
theorem largestModulus_five : largestModulus 5 = {12} := by
  have great : IsGreatest (({2,3,4,6,12} : Finset ℕ) : Set ℕ) 12 := by
    constructor
    · decide
    · intro y hy
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hy
      omega
  ext n
  constructor
  · rintro ⟨M,irr,hk,gr⟩
    obtain rfl := (classify_five M hk).mp irr.1
    exact gr.unique great
  · rintro (rfl : n = 12)
    exact ⟨_,five_irreducible _ classicalFiveCover (by decide),by decide,great⟩

theorem maxReciprocalSum_five : maxReciprocalSum 5 = 4/3 := by
  have sum_five : ∑ m ∈ ({2,3,4,6,12} : Finset ℕ), (m : ℝ)⁻¹ = 4/3 := by
    norm_num [Finset.sum_insert]
  unfold maxReciprocalSum
  have sets : {s : ℝ | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = 5 ∧
      s = ∑ m ∈ M, (m : ℝ)⁻¹} = {4/3} := by
    ext s
    constructor
    · rintro ⟨M,irr,hk,rfl⟩
      obtain rfl := (classify_five M hk).mp irr.1
      exact sum_five
    · rintro (rfl : s = 4/3)
      exact ⟨_,five_irreducible _ classicalFiveCover (by decide),by decide,sum_five.symm⟩
  rw [sets,csSup_singleton]

end Erdos1189.Enumeration

namespace Erdos1189.Enumeration

/-- The modulus 2 covers the odd integers and the doubled system covers the even ones. -/
def doubleModuli (M : Finset ℕ) : Finset ℕ := insert 2 (M.image (2 * ·))

theorem double_covers (M : Finset ℕ) (h : IsCoveringSet M) : IsCoveringSet (doubleModuli M) := by
  obtain ⟨good,a,cover⟩ := h
  constructor
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · decide
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hd
      have := good m hm
      omega
  · refine ⟨fun d => if d = 2 then 1 else 2*a (d/2),?_⟩
    intro z
    by_cases odd : z%2=1
    · exact ⟨2,Finset.mem_insert_self ..,by simpa [Int.ModEq] using odd⟩
    · obtain ⟨m,hm,hz⟩ := cover (z/2)
      refine ⟨2*m,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hm,rfl⟩),?_⟩
      have big := good m hm
      have ne : 2*m ≠ 2 := by omega
      simp only [if_neg ne,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.cast_mul,Nat.cast_ofNat]
      have ez : z = 2*(z/2) := by omega
      simpa only [← ez] using (hz.mul_left' (c := (2:ℤ)))

private def parityPart (M N : Finset ℕ) (a : ℕ → ℤ) (p : ℤ) :=
  M.filter (fun m => 2*m ∈ N ∧ a (2*m) ≡ p [ZMOD 2])

private theorem parityPart_cover (M N : Finset ℕ) (good : ∀ m ∈ M, 1<m)
    (sub : N ⊆ doubleModuli M) (a : ℕ → ℤ)
    (cover : ∀ z : ℤ, ∃ d ∈ N, z ≡ a d [ZMOD (d:ℤ)])
    (p : ℤ) (avoid : 2 ∈ N → ¬ p ≡ a 2 [ZMOD 2]) :
    IsCoveringSet (parityPart M N a p) := by
  refine ⟨fun m hm => good m (Finset.mem_filter.mp hm).1,fun m => (a (2*m)-p)/2,?_⟩
  intro z
  obtain ⟨d,hd,hz⟩ := cover (2*z+p)
  rcases Finset.mem_insert.mp (sub hd) with rfl | him
  · exact (avoid hd (by simpa [Int.ModEq,Int.add_emod] using hz)).elim
  · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp him
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp hz
    push_cast at hq
    have rearr : a (2*m) = 2*(z + (m:ℤ)*q) + p := by linarith only [hq]
    refine ⟨m,Finset.mem_filter.mpr ⟨hm,hd,?_⟩,?_⟩
    · rw [rearr]
      simp [Int.ModEq,Int.add_emod]
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨q,?_⟩
      change (a (2*m)-p)/2-z = (m:ℤ)*q
      rw [rearr]
      omega

theorem double_irreducible (M : Finset ℕ) (irr : IsIrreducibleCoveringSet M) :
    IsIrreducibleCoveringSet (doubleModuli M) := by
  refine ⟨double_covers M irr.1,?_⟩
  rintro N sub ⟨_,a,cover⟩
  have full (p : ℤ) (avoid : 2 ∈ N → ¬ p ≡ a 2 [ZMOD 2]) :
      ∀ m ∈ M, 2*m ∈ N ∧ a (2*m) ≡ p [ZMOD 2] := by
    have hP := parityPart_cover M N irr.1.1 sub.le a cover p avoid
    have eq : parityPart M N a p = M := by
      by_contra ne
      exact irr.2 _ (ssubset_of_subset_of_ne (Finset.filter_subset _ _) ne) hP
    intro m hm
    exact (Finset.mem_filter.mp (eq.symm ▸ hm : m ∈ parityPart M N a p)).2
  let p := a 2 + 1
  have fp := full p (fun _ => by simp [p,Int.ModEq]; omega)
  by_cases two : 2 ∈ N
  · apply sub.not_ge
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | him
    · exact two
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp him
      exact (fp m hm).1
  · have other := full (p+1) (fun h => (two h).elim)
    obtain ⟨m,hm,_⟩ := irr.1.2.choose_spec 0
    have bad := (fp m hm).2.symm.trans (other m hm).2
    change p%2 = (p+1)%2 at bad
    omega

end Erdos1189.Enumeration

namespace Erdos1189.Enumeration

private theorem mem_double (M : Finset ℕ) {m : ℕ} (hm : 1 < m) :
    2*m ∈ doubleModuli M ↔ m ∈ M := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp h
      have : d = m := by omega
      simpa [this] using hd
  · intro h
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,h,rfl⟩)

theorem card_double (M : Finset ℕ) (good : ∀ m ∈ M, 1<m) :
    (doubleModuli M).card = M.card + 1 := by
  have fresh : 2 ∉ M.image (2*·) := by
    intro h
    obtain ⟨m,hm,eq⟩ := Finset.mem_image.mp h
    have := good m hm
    omega
  simp only [doubleModuli,Finset.card_insert_of_notMem fresh]
  rw [Finset.card_image_of_injective _ (by intro a b h; change 2*a = 2*b at h; omega)]

theorem irreducible_finite (k : ℕ) :
    {M : Finset ℕ | IsIrreducibleCoveringSet M ∧ M.card = k}.Finite := by
  apply ((Finset.Icc 2 (2^(k-1))).powersetCard k).finite_toSet.subset
  rintro M ⟨irr,hk⟩
  apply Finset.mem_powersetCard.mpr
  exact ⟨fun m hm => Finset.mem_Icc.mpr ⟨irr.1.1 m hm,by simpa [hk] using simpsonBound M irr m hm⟩,hk⟩

theorem count_le_succ (k : ℕ) : irreducibleCount k ≤ irreducibleCount (k+1) := by
  unfold irreducibleCount
  refine Set.ncard_le_ncard_of_injOn doubleModuli ?_ ?_ (irreducible_finite _)
  · rintro M ⟨irr,hk⟩
    exact ⟨double_irreducible M irr,(card_double M irr.1.1).trans (by rw [hk])⟩
  · rintro M ⟨hm,_⟩ N ⟨hn,_⟩ eq
    ext m
    constructor
    · intro ha
      have big := hm.1.1 m ha
      exact (mem_double N big).mp (eq ▸ (mem_double M big).mpr ha)
    · intro hb
      have big := hn.1.1 m hb
      exact (mem_double M big).mp (eq.symm ▸ (mem_double N big).mpr hb)

theorem irreducibleCount_monotone : Monotone irreducibleCount :=
  monotone_nat_of_le_succ count_le_succ

end Erdos1189.Enumeration

namespace Erdos1189.Enumeration

theorem exists_iff_at_least_five (k : ℕ) :
    (∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k) ↔ 5 ≤ k := by
  constructor
  · rintro ⟨M,irr,rfl⟩
    exact at_least_five_of_irreducible M irr
  · intro hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨_,five_irreducible _ classicalFiveCover (by decide),by decide⟩
    | succ k _ ih =>
      obtain ⟨M,irr,hk⟩ := ih
      exact ⟨_,double_irreducible M irr,(card_double M irr.1.1).trans (by rw [hk])⟩

end Erdos1189.Enumeration
