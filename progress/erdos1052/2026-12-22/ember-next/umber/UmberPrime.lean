import UmberChoose

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- A finite Chebyshev bound, with the logarithmic weight supplied by the cutoff. -/
theorem umber_prime_bound {P : Finset ℕ} (h : ∀p∈P, p.Prime ∧ 2^b<p ∧ p≤M) :
    b*P.card≤2*M := by
  induction M using Nat.strong_induction_on generalizing P with
  | h M ih =>
    by_cases tiny : M≤1
    · have emp : P=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have := (h p hp).1.two_le
        have := (h p hp).2.2
        omega
      simp [emp]
    let lo := P.filter fun p => p≤(M+1)/2
    let hi := P.filter fun p => ¬p≤(M+1)/2
    have a : b*lo.card≤2*((M+1)/2) := by
      apply ih _ (by omega)
      intro p hp
      obtain ⟨mem,le⟩ := mem_filter.mp hp
      exact ⟨(h p mem).1,(h p mem).2.1,le⟩
    have c : b*hi.card≤2*(M/2) := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      have dv : (∏ p∈hi,p)∣M.choose (M/2) := by
        apply prod_primes_dvd _ (fun p hp => (h p (mem_filter.mp hp).1).1.prime)
        intro p hp
        obtain ⟨mem,lt⟩ := mem_filter.mp hp
        exact umber_choose (h p mem).1 (h p mem).2.2 (by omega)
      have prod : 2^(b*hi.card)≤∏ p∈hi,p := by
        apply umber_product
        intro p hp
        have step := h p (mem_filter.mp hp).1
        exact ⟨step.1,step.2.1⟩
      exact prod.trans ((Nat.le_of_dvd (Nat.choose_pos (by omega)) dv).trans (umber_central _))
    have eq : lo.card+hi.card=P.card := card_filter_add_card_filter_not (s:=P) (fun p => p≤(M+1)/2)
    rw [←eq,mul_add]
    omega

def umberPrimes (M b : ℕ) : Finset ℕ :=
  (range (M+1)).filter fun p => p.Prime ∧ 2^b<p

theorem umber_primes (M b : ℕ) : b*(umberPrimes M b).card≤2*M := by
  apply umber_prime_bound
  intro p hp
  obtain ⟨le,pr,gt⟩ := mem_filter.mp hp
  exact ⟨pr,gt,Nat.le_of_lt_succ (mem_range.mp le)⟩

#print axioms umber_prime_bound
#print axioms umber_primes

end FiveSeedForest
