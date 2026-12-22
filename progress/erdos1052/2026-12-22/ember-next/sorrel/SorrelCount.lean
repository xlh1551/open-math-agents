import SorrelKey

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

set_option exponentiation.threshold 20000

def sorrelU (M : ℕ) := 2^264*ivySize M
def sorrelE (M : ℕ) :=
  (sorrelQ M).biUnion fun q => (range (sorrelU M)).biUnion fun u => sorrelBin q u

theorem sorrel_card (M : ℕ) : (sorrelE M).card≤2^529*(ivySize M)^3 := by
  have step (q : ℕ) : ((range (sorrelU M)).biUnion fun u => sorrelBin q u).card ≤
      sorrelU M*(2*sorrelU M) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (s:=range (sorrelU M)) (fun u hu =>
      (sorrel_primes q u).trans (Nat.mul_le_mul_left 2 (mem_range.mp hu).le))).trans
    rw [sum_const,smul_eq_mul,card_range]
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=sorrelQ M) (fun q _ => step q)).trans
  rw [sum_const,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (sorrel_count M)).trans
  unfold sorrelU
  rw [show (2:ℕ)^529=2^264*2*2^264 by decide]
  apply le_of_eq
  ring

theorem sorrel_power (pos : 0<M) : (sorrelE M).card^32≤2^17687*M^45 := by
  have bound := Nat.pow_le_pow_left (sorrel_card M) 32
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm 3 32,pow_mul (ivySize M)] at bound
  apply bound.trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ivy_scale pos) 3)).trans
  rw [mul_pow (2^253),←pow_mul (2:ℕ) 253,←pow_mul M,←mul_assoc,←pow_add]

theorem sorrel_mem (A : IvyInput e) (ep : e.Prime) (high : 100*M<e)
    (big : 1<d) (other : 1<f) (df : d*f=2^e+1) (split : e=a+c) (lt : a<c)
    (excess : d+2^(c-a)*f=2*2^c+q) (cap : q≤M) :
    e∈sorrelE M := by
  obtain ⟨r,nine,first,second,side⟩ := A d f a c big other df split lt
  obtain ⟨v,hv,link,_⟩ := yew_identity df split lt
  have vr := Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (link.symm.trans first)
  have vq := Nat.add_left_cancel (hv.symm.trans excess)
  subst r
  subst v
  obtain ⟨lim,no,law⟩ := side (by omega)
  have depth : 20*M<2^(c-a) := by omega
  have legal := law (by omega)
  have mem := sorrel_word nine second legal cap depth
  have cut : c-a<sorrelU M :=
    (linden_bound nine second no legal).trans_le (Nat.mul_le_mul_left _ (ivy_mono cap))
  have ne : ¬3∣f := by have := sorrel_three legal;omega
  have odd := Nat.odd_iff.mpr (ep.eq_two_or_odd.resolve_left (by omega))
  have wide : 20*q<2^(c-a) := by omega
  have key := sorrel_divides ep odd df ne nine split lt excess wide
  refine mem_biUnion.mpr ⟨q,mem,mem_biUnion.mpr ⟨c-a,mem_range.mpr cut,?_⟩⟩
  rw [sorrelBin,if_pos ⟨nine,wide⟩]
  exact Nat.mem_primeFactors.mpr ⟨ep,key,(sorrel_size nine wide).1.ne'⟩

#print axioms sorrel_card
#print axioms sorrel_power
#print axioms sorrel_mem

end FiveSeedForest
