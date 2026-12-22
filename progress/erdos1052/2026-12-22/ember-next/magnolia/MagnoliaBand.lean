import MagnoliaWide

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem magnolia_wide_bin (size : 3≤M) (cap : q≤2^M) : (laurelBin M q).card≤4 := by
  have step (a : ℕ) : ((range 2).biUnion fun b => laurelFiber M q a b).card≤2 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (s:=range 2) (fun b _ => magnolia_wide_fiber size cap a b)).trans
    rw [sum_const,smul_eq_mul,card_range,mul_one]
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range 2) (fun a _ => step a)).trans
  rw [sum_const,smul_eq_mul,card_range]

theorem magnolia_wide_card (size : 3≤M) (Q : Finset ℕ) (small : ∀q∈Q,q≤2^M) :
    (laurelBand M Q).card≤4*Q.card := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=Q) (fun q hq => magnolia_wide_bin size (small q hq))).trans
  rw [sum_const,smul_eq_mul,mul_comm]

theorem magnolia_wide_mem {Q : Finset ℕ} (lo : 100*M<e) (hi : e≤200*M)
    (df : d*f=2^e+1) (split : e=a+c) (lt : a<c)
    (ex : d+2^(c-a)*f=2*2^c+q) (two : 2^(c-a)*elmDistance f (2^a)^2+1=f*q)
    (sm : c-a<M) (hit : q∈Q) : e∈laurelBand M Q := by
  have odd := acacia_odd two (by omega)
  have qp : 0<q := by have := Nat.odd_iff.mp odd;omega
  have link := laurel_square df split lt ex
  refine mem_biUnion.mpr ⟨q,hit,mem_biUnion.mpr
    ⟨if e≤150*M then 0 else 1,mem_range.mpr (by split <;> decide),mem_biUnion.mpr
      ⟨c%2,mem_range.mpr (by omega),mem_filter.mpr
        ⟨mem_range.mpr (by omega),rfl,c,rfl,lo,c-a,_,sm,by omega,laurel_odd odd link,
          laurel_lower qp (by omega) link,link⟩⟩⟩⟩

theorem magnolia_wide_witness (large : 4*L<2^c)
    (_big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (upper : e<2*c)
    (fail : elmDistance d (2^c)^2≤L*2^c) :
    ∃f a q : ℕ,1<f ∧ d*f=2^e+1 ∧ e=a+c ∧ a<c ∧
      d+2^(c-a)*f=2*2^c+q ∧ 2^(c-a)*elmDistance f (2^a)^2+1=f*q ∧ q≤2*L+2 := by
  by_cases far : 2^c≤2*elmDistance d (2^c)
  · exact (fail.not_gt (hazel_far large far)).elim
  have near : 2^c<2*d := by unfold elmDistance at far;omega
  have le : c≤e := by
    by_contra! gt
    have wide := Nat.pow_le_pow_right (by decide : 0<2) (show e+1≤c by omega)
    rw [pow_succ] at wide
    omega
  obtain ⟨f,df⟩ := dv
  have other : 1<f := by
    rw [df] at proper
    exact lt_of_not_ge (fun h => proper.not_ge ((Nat.mul_le_mul_left _ h).trans (mul_one _).le))
  obtain ⟨q,ex,first,second⟩ := yew_identity (a:=e-c) (c:=c) df.symm (by omega) (by omega)
  refine ⟨f,e-c,q,other,df.symm,by omega,by omega,ex,second,?_⟩
  by_contra! grow
  exact fail.not_gt (hazel_close near (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) first grow)

#print axioms magnolia_wide_bin
#print axioms magnolia_wide_card
#print axioms magnolia_wide_mem
#print axioms magnolia_wide_witness

end FiveSeedForest
