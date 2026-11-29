import FiveNoFiveTenForced
namespace FiveNoFive
open Finset
open OrdinaryDyadicSupport (SmoothData)

/-- A smaller set of bases suffices for those terminals whose entire shift uses those bases. -/
theorem restricted_terminal_mass {P B C : Finset ℕ} (H : SmoothData P B) (CB : C⊆B)
    (evenShift : ∀p∈P,2∣p+1) {t : ℕ} (tp : 2≤t) (K : Finset ℕ)
    (known : ∀k∈K,k≠0 ∧ (2*k≤t+1 ∨ 2*k-1∉P) ∧ k.primeFactors⊆C) :
    ∑p∈terminals P C t,weight p ≤ terminalRatio t*(geomTotal C-reciprocal K) := by
  let A := terminals P C t
  have sub : A⊆P := (filter_subset ..).trans (filter_subset ..)
  have fix : terminals A C t=A := by
    ext p
    constructor
    · intro pm;exact (mem_filter.mp (mem_filter.mp pm).1).1
    · intro pm
      obtain ⟨lp,sm⟩ := mem_filter.mp pm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨pm,(mem_filter.mp lp).2⟩,sm⟩
  have H' : SmoothData A C :=
    ⟨fun p pm => H.bases p (CB pm),fun p pm => H.big p (sub pm),
     fun p pm => Or.inl (mem_filter.mp pm).2,
     fun p pm q qm r rm dv1 dv2 => H.unique p (sub pm) q (sub qm) r (sub rm) dv1 dv2⟩
  have bound := terminal_mass_with_exclusions H' (fun p pm => evenShift p (sub pm)) tp K (fun k km =>
    ⟨(known k km).1,(known k km).2.1.imp_right (fun notin pm => notin (sub pm)),(known k km).2.2⟩)
  rwa [fix] at bound

/-- If few shifts use one exceptional base, their low and high contributions use one common count. -/
theorem exceptional_reciprocal {P B : Finset ℕ} (H : SmoothData P B) (r : ℕ)
    (evenShift : ∀p∈P,2∣p+1) {t : ℕ} (tp : 2≤t) (K : Finset ℕ)
    (known : ∀k∈K,k≠0 ∧ (2*k≤t+1 ∨ 2*k-1∉P) ∧ k.primeFactors⊆B.erase r)
    {baseCount exceptional : ℕ} (low : (smallTerminals P (B.erase r) t).card≤baseCount)
    (uses : (P.filter (fun p => r∣p+1)).card≤exceptional) :
    reciprocal (large P t) ≤
      2*(((baseCount+exceptional:ℕ):ℚ)/t+terminalRatio t*(geomTotal (B.erase r)-reciprocal K)) := by
  classical
  let lo := smallTerminals P B t
  let hi := terminals P B t
  let goodLo := smallTerminals P (B.erase r) t
  let goodHi := terminals P (B.erase r) t
  let U := P.filter (fun p => r∣p+1)
  have subL : goodLo⊆lo := fun p pm => mem_filter.mpr ⟨(mem_filter.mp pm).1,(mem_filter.mp pm).2.trans (erase_subset ..)⟩
  have subH : goodHi⊆hi := fun p pm => mem_filter.mpr ⟨(mem_filter.mp pm).1,(mem_filter.mp pm).2.trans (erase_subset ..)⟩
  have spend {p : ℕ} (sup : (p+1).primeFactors⊆B) (fail : ¬(p+1).primeFactors⊆B.erase r) : r∣p+1 := by
    by_contra nd
    apply fail
    intro q qm
    exact mem_erase.mpr ⟨fun e => nd (e ▸ Nat.dvd_of_mem_primeFactors qm),sup qm⟩
  have subset : (lo \ goodLo) ∪ (hi \ goodHi) ⊆ U := by
    intro p pm
    rcases mem_union.mp pm with l|h
    · obtain ⟨lm,no⟩ := mem_sdiff.mp l
      obtain ⟨lp,base⟩ := mem_filter.mp lm
      exact mem_filter.mpr ⟨(mem_filter.mp lp).1,spend base (fun ok => no (mem_filter.mpr ⟨lp,ok⟩))⟩
    · obtain ⟨hm,no⟩ := mem_sdiff.mp h
      obtain ⟨hp,base⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,spend base (fun ok => no (mem_filter.mpr ⟨hp,ok⟩))⟩
  have dis : Disjoint (lo \ goodLo) (hi \ goodHi) := disjoint_left.mpr fun p pl ph => by
    have l : p≤t := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp pl).1).1).2
    have h : t<p := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ph).1).1).2
    omega
  have both := (card_le_card subset).trans uses
  rw [card_union_of_disjoint dis] at both
  have cardL : lo.card + (hi \ goodHi).card ≤ baseCount+exceptional := by
    change goodLo.card≤baseCount at low
    have := card_sdiff_add_card_eq_card subL
    omega
  have lowbound : (lo.card:ℚ)/t+((hi \ goodHi).card:ℚ)/t ≤ ((baseCount+exceptional:ℕ):ℚ)/t := by
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast cardL
  have exmass : ∑p∈hi \ goodHi,weight p ≤ ((hi \ goodHi).card:ℚ)/t := by
    calc _ ≤ ∑_p∈hi \ goodHi,1/(t:ℚ) := by
            apply sum_le_sum
            intro p pm
            have ge : t+1≤p := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp pm).1).1).2
            have eq : (t:ℚ)+1≤p := by exact_mod_cast ge
            exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0<t)) (by linarith)
         _ = _ := by simp [div_eq_mul_inv]
  have smooth := restricted_terminal_mass H (erase_subset r B) evenShift tp K known
  have tail := forest_tail_sharp H t tp
  have spl : (∑p∈hi \ goodHi,weight p)+(∑p∈goodHi,weight p)=∑p∈hi,weight p := sum_sdiff subH
  have le : reciprocal (large P t)≤∑p∈large P t,weight p := by
    apply sum_le_sum
    intro p pm
    have gt : (2:ℚ)<p := by exact_mod_cast H.big p (mem_filter.mp pm).1
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  change ∑p∈goodHi,weight p ≤ _ at smooth
  change _ ≤ 2*((lo.card:ℚ)/t+∑p∈hi,weight p) at tail
  linarith only [le,tail,spl,smooth,exmass,lowbound]
end FiveNoFive
