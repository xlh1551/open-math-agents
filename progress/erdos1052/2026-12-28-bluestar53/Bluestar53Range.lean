import Bluestar53Factor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- In the square case k is the repeated prime. It can exceed l. -/
def bstCap (s t i k : ℕ) : ℕ :=
  511705088 * 1024 / (acnWeight s * 2^t * k^i)

def bstPrimes (s t i : ℕ) : Finset ℕ :=
  (Ico 3 512).filter fun k =>
    (if i = 1 then k < bstCap s t i k else 3 ≤ bstCap s t i k) ∧ k.Prime

def bstBase (s t i k : ℕ) : ℕ := (s^(2^t))^(k^(i-1))

def bstTest : Prop :=
  ∀ s ∈ crlLabels 53, ∀ t ∈ Ico (yrrLevel s) 28, ∀ i ∈ Ico 1 3,
    ∀ k ∈ bstPrimes s t i, ∀ p ∈ crlLabels 53, ∀ l : ℕ, 0 < l → l ≤ bstCap s t i k →
      ¬p^7 ∣ bflEval (bstBase s t i k) ((bstBase s t i k)^k) l

variable {n s t i k l : ℕ} {S : Finset ℕ}

theorem bst_bits (sm : s ∈ crlLabels 53) (tm : t ∈ Ico (yrrLevel s) 28)
    (im : i ∈ Ico 1 3) (km : k ∈ bstPrimes s t i) :
    k < 2^9 ∧ k^(i-1) < 2^9 ∧ bstCap s t i k < 2^17 := by
  obtain ⟨low,hi⟩ := mem_Ico.mp (mem_filter.mp km).1
  obtain ⟨left,right⟩ := mem_Ico.mp im
  have scaled := (ant_bases s sm).2.2.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two (mem_Ico.mp tm).1))
  have part : 3 ≤ k^i := by
    apply low.trans
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < k) left
  have den := Nat.mul_le_mul scaled part
  have pos : 0 < acnWeight s * 2^t * k^i :=
    lt_of_lt_of_le (by decide : 0 < 4185 * 512 * 3) den
  refine ⟨hi,?_,(Nat.div_lt_iff_lt_mul pos).mpr ?_⟩
  · interval_cases i
    · simp
    · simpa using hi
  exact lt_of_lt_of_le (by decide : 511705088 * 1024 < 2^17 * (4185 * 512 * 3))
    (Nat.mul_le_mul_left _ den)

#print axioms bst_bits

/-- A mixed divisor k^i*l bounds k by the square root of the odd part.
The quotient by k^i gives the full range of the remaining prime. -/
theorem bst_range (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) (pk : k.Prime) (pl : l.Prime) (mode : (i = 1 ∧ k < l) ∨ i = 2)
    (odd : ¬2 ∣ k^i*l) (dv : k^i*l ∣ bgnOdd n s) :
    k ∈ bstPrimes s (padicValNat 2 (n.factorization s)) i ∧
      l ≤ bstCap s (padicValNat 2 (n.factorization s)) i k := by
  have low : 3 ≤ k := by
    have ne : k ≠ 2 := by
      intro eq
      have two : 2 ∣ k := by rw [eq]
      exact odd (dvd_mul_of_dvd_left (two.trans (dvd_pow_self k (by omega : i ≠ 0))) _)
    have two := pk.two_le
    omega
  have low' : 3 ≤ l := by
    have ne : l ≠ 2 := fun eq => odd (by rw [eq]; exact dvd_mul_left _ _)
    have two := pl.two_le
    omega
  have cap := Nat.le_of_dvd (Nat.pos_of_ne_zero (bgn_nonzero D sm)) dv
  have wide : k^2 ≤ k^i*l := by
    rcases mode with ⟨rfl,lt⟩|rfl
    · rw [pow_one,pow_two]
      exact Nat.mul_le_mul_left _ lt.le
    exact Nat.le_mul_of_pos_right _ pl.pos
  have hi : k < 512 := by
    by_contra! bad
    exact (by decide : ¬(512:ℕ)^2 < 2^18)
      (((Nat.pow_le_pow_left bad 2).trans (wide.trans cap)).trans_lt
        (ant_range D large cost at60 sm).2.2)
  have shape := (scl_equality D large cost).1
  have weight : 0 < acnWeight s :=
    lt_of_lt_of_le (by decide : 0 < 3542) (ant_bases s (shape ▸ sm)).2.1
  have bound := (single_le_sum (f := fun p => acnWeight p * n.factorization p)
    (fun _ _ => Nat.zero_le _) sm).trans (acn_height D large cost at60)
  have width : l ≤ bstCap s (padicValNat 2 (n.factorization s)) i k := by
    unfold bstCap
    apply (Nat.le_div_iff_mul_le (by positivity :
      0 < acnWeight s * 2^(padicValNat 2 (n.factorization s)) * k^i)).mpr
    rw [mul_comm l,mul_assoc _ (k^i)]
    apply (Nat.mul_le_mul_left _ cap).trans
    rwa [bgnOdd,mul_assoc,Nat.pow_padicValNat_mul_divMaxPow]
  refine ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨low,hi⟩,?_,pk⟩,width⟩
  split <;> omega

#print axioms bst_range

theorem bst_mixed (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : bstTest) (sm : s ∈ S) (pk : k.Prime) (pl : l.Prime)
    (ne : k ≠ l) (mode : (i = 1 ∧ k < l) ∨ i = 2) (dv : k^i*l ∣ bgnOdd n s) :
    axpPair n s (k^i*l) ∈ antOther n S := by
  obtain ⟨hs,pos⟩ := acn_base D sm
  have shape := (scl_equality D large cost).1
  have odd : ¬2 ∣ k^i*l := fun two => Nat.not_dvd_divMaxPow (by decide : 1 < 2)
    pos.ne' (two.trans dv)
  have lo : 1 ≤ padicValNat 2 (n.factorization s) :=
    (padicValNat_dvd_iff_le pos.ne').mp (by rw [pow_one]; exact cst_even D sm)
  have diff : k^i*l ≠ 1 :=
    (pl.one_lt.trans_le (Nat.le_mul_of_pos_left _ (pow_pos pk.pos i))).ne'
  obtain ⟨bot,top,_⟩ := ant_range D large cost at60 sm
  obtain ⟨km,width⟩ := bst_range D large cost at60 sm pk pl mode odd dv
  have im : i ∈ Ico 1 3 := mem_Ico.mpr (by omega)
  have check (p : ℕ) (pm : p ∈ S) :=
    test s (shape ▸ sm) _ (mem_Ico.mpr ⟨bot,top⟩) i im k km p (shape ▸ pm) l pl.pos width
  have base := (ant_bases s (shape ▸ sm)).1
  refine mem_filter.mpr ⟨axp_pair D sm dv diff,?_⟩
  rcases mode with ⟨rfl,lt⟩|rfl
  · rw [pow_one] at odd ⊢
    refine bfl_qualify (by omega : 1 < s) base pk pl lt odd lo ?_
    intro p pm
    simpa only [bstBase,Nat.sub_self,pow_zero,pow_one,bflEval] using check p pm
  refine bst_qualify (by omega : 1 < s) base pk pl ne odd lo ?_
  intro p pm
  simpa only [bstBase,show (2:ℕ)-1 = 1 by decide,pow_one] using check p pm

#print axioms bst_mixed

end FiveSeedForest
