import Ternary764Exceptions
import Ternary764Chains
import Ternary764Effective
open Finset
namespace Ternary764.Forest
set_option maxRecDepth 14000

def stage (L V : ℕ) : ℕ → ℕ
  | 0 => L
  | j+1 => max L (2^V*3^764*4^(chainBound (stage L V j)))

private theorem rank_lt {E : Finset ℕ} {b d : ℕ} (bm : b∈E) (lt : b<d) :
    (E.filter (·<b)).card < (E.filter (·<d)).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_exists_subset_erase.mpr
  refine ⟨b,Finset.mem_filter.mpr ⟨bm,lt⟩,?_⟩
  intro r rm
  obtain ⟨re,rb⟩ := Finset.mem_filter.mp rm
  exact Finset.mem_erase.mpr ⟨rb.ne,Finset.mem_filter.mpr ⟨re,rb.trans lt⟩⟩

/-- A bound for the whole forest from a count of 7 mod 8 primes and a cap on the
primes whose successors contain a given power of two. -/
theorem bounded_by_profile {B k L V N : ℕ} {S : Finset ℕ} (H : Completion B k S)
    (tally : (high S).card ≤ N) (cap : ∀ q∈S, 2^V∣q+1 → q≤L) : ∀ q∈S,
    q ≤ chainBound (stage L V (2*N+3*764+1)) := by
  let E := exceptions S
  have anchor := chain_anchor H.primes (regular H)
  have bounded : ∀ j b, b∈E → (E.filter (·<b)).card < j → b≤stage L V j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro b bm rank
      have bs : b∈S := (Finset.mem_inter.mp bm).1
      let M := chainBound (stage L V j)
      have childSmall : ∀ r∈S, r<b → r≤M := by
        intro r rm rb
        obtain ⟨u,um,ur,rbound⟩ := anchor r rm
        have less := rank_lt (E:=E) um (ur.trans_lt rb)
        exact rbound.trans (chainBound_mono (ih u um (by omega)))
      change b ≤ max L (2^V*3^764*4^M)
      by_contra! large
      have lb := (le_max_left ..).trans_lt large
      have mass := (le_max_right ..).trans_lt large
      have cut : 2^V*3^764*4^M < b+1 := Nat.lt_succ_of_lt mass
      rcases next_or_twos H bs cut with dyadic | ⟨r,rm,_,gt,rb,_⟩
      · exact (not_le_of_gt lb) (cap b bs dyadic)
      · exact (not_le_of_gt gt) (childSmall r rm rb)
  intro q qm
  obtain ⟨b,bm,_,value⟩ := anchor q qm
  have card := (Finset.card_filter_le (s:=E) (fun u => u<b)).trans (exception_count_of_card H tally)
  exact value.trans (chainBound_mono (bounded _ b bm (by omega)))

theorem bounded_by_sevens {B k L : ℕ} {S : Finset ℕ} (H : Completion B k S)
    (cap : ∀ q∈S, 8∣q+1 → q≤L) : ∀ q∈S,
    q ≤ chainBound (stage L 3 (2*(L+1)+3*764+1)) := by
  have hi : high S ⊆ Finset.range (L+1) := by
    intro q qm
    obtain ⟨qs,e⟩ := Finset.mem_filter.mp qm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (cap q qs e))
  exact bounded_by_profile H (by simpa using Finset.card_le_card hi) cap

end Forest

/-- Every sufficiently large binary exponent forces a large support prime 7 modulo 8. -/
theorem large_seven_mod_eight (L : ℕ) : ∃ A : ℕ, ∀ a k : ℕ, ∀ S : Finset ℕ,
    A<a → Completion (2^a+1) k S → ∃ q∈S, L<q ∧ q%8=7 := by
  let M := Forest.chainBound (Forest.stage L 3 (2*(L+1)+3*764+1))
  let K := M+1
  refine ⟨(K+1212)*2^(K+1),?_⟩
  intro a k S above H
  by_contra! no
  have cap : ∀ q∈S,8∣q+1 → q≤L := by
    intro q qm dv
    by_contra! high
    have := no q qm high
    omega
  have sub : S⊆Finset.range (M+1) := fun q qm =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Forest.bounded_by_sevens H cap q qm))
  have small : S.card ≤ K := by simpa only [K,Finset.card_range] using Finset.card_le_card sub
  exact (not_le_of_gt above) (explicit_support H small)
/-- Beyond every exponent threshold prescribed by L,N,V, either many distinct
large primes are 7 modulo 8, or one large prime is −1 modulo 2^V. -/
theorem large_dyadic_profile (L N V : ℕ) : ∃ A : ℕ, ∀ a k : ℕ, ∀ S : Finset ℕ,
    A<a → Completion (2^a+1) k S →
    N<((Forest.high S).filter (L<·)).card ∨ ∃ q∈S, L<q ∧ 2^V∣q+1 := by
  let M := Forest.chainBound (Forest.stage L V (2*(N+(L+1))+3*764+1))
  obtain ⟨A,stop⟩ := bounded_support (M+1)
  refine ⟨A,?_⟩
  intro a k S above H
  by_contra! neither
  obtain ⟨few,no⟩ := neither
  have cap : ∀ q∈S,2^V∣q+1 → q≤L := by
    intro q qm dv
    by_contra! large
    exact no q qm large dv
  have small : ((Forest.high S).filter (fun q => ¬ L<q)) ⊆ Finset.range (L+1) := by
    intro q qm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp (Finset.mem_filter.mp qm).2))
  have size := Finset.card_le_card small
  rw [Finset.card_range] at size
  have split := Finset.card_filter_add_card_filter_not (s:=Forest.high S) (L<·)
  have full : (Forest.high S).card ≤ N+(L+1) := by omega
  have sub : S ⊆ Finset.range (M+1) := fun q qm =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Forest.bounded_by_profile H full cap q qm))
  exact (not_le_of_gt above) (stop a k S H (by simpa only [Finset.card_range] using Finset.card_le_card sub))
end Ternary764
