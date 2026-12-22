import SorrelOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

def sorrelK (q u : ℕ) := (3+2^u-q)^2-8*2^u

theorem sorrel_size (nine : 9≤q) (big : 20*q<2^u) :
    0<sorrelK q u ∧ sorrelK q u≤2^(2*u) := by
  have hi : 3+2^u-q≤2^u := by omega
  have lo : 2^u≤2*(3+2^u-q) := by omega
  have pos : 0<2^u := by positivity
  have step := Nat.mul_lt_mul_of_pos_right (show 32<2^u by omega) pos
  have bound := Nat.pow_le_pow_left lo 2
  rw [mul_pow,sq (2^u)] at bound
  unfold sorrelK
  rw [mul_comm 2 u,pow_mul]
  constructor
  · omega
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hi 2)

theorem sorrel_divides (ep : e.Prime) (odd : Odd e) (df : d*f=2^e+1) (ne : ¬3∣f) (nine : 9≤q)
    (split : e=a+c) (lt : a<c) (excess : d+2^(c-a)*f=2*2^c+q) (big : 20*q<2^(c-a)) :
    e∣sorrelK q (c-a) := by
  obtain ⟨dm,fm⟩ := sorrel_pair ep odd df ne
  have sum := dm.add (fm.mul_left (2^(c-a)))
  rw [excess,mul_one] at sum
  have link : 2*2^c ≡ 3+2^(c-a)-q [MOD e] := by
    apply Nat.ModEq.add_right_cancel' q
    rwa [Nat.sub_add_cancel (by omega : q≤3+2^(c-a))]
  have sqr := link.pow 2
  have fer := Nat.ModEq.pow_card_sub_one_eq_one ep (Nat.coprime_two_left.mpr odd)
  have red : (2*2^c)^2 ≡ 8*2^(c-a) [MOD e] := by
    rw [←pow_succ',←pow_mul,show (c+1)*2=e-1+(3+(c-a)) by omega,pow_add]
    simpa only [one_mul,pow_add,show (2:ℕ)^3=8 by decide] using fer.mul_right (2^(3+(c-a)))
  have same := red.symm.trans sqr
  unfold sorrelK
  have pos := (sorrel_size nine big).1
  unfold sorrelK at pos
  exact (Nat.modEq_iff_dvd' (by omega : 8*2^(c-a)≤(3+2^(c-a)-q)^2)).mp same

def sorrelBin (q u : ℕ) :=
  if 9≤q ∧ 20*q<2^u then (sorrelK q u).primeFactors else (∅ : Finset ℕ)

theorem sorrel_primes (q u : ℕ) : (sorrelBin q u).card≤2*u := by
  unfold sorrelBin
  split
  · next h =>
      obtain ⟨pos,cap⟩ := sorrel_size h.1 h.2
      apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      have low : ∏ _p ∈ (sorrelK q u).primeFactors, 2 ≤ ∏ p ∈ (sorrelK q u).primeFactors, p :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
      rw [prod_const] at low
      exact low.trans ((Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd _)).trans cap)
  · simp

#print axioms sorrel_size
#print axioms sorrel_divides
#print axioms sorrel_primes

end FiveSeedForest
