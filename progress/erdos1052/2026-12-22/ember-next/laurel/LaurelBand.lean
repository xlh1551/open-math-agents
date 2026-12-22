import LaurelFiber

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def laurelBin (M q : ℕ) :=
  (range 2).biUnion fun a => (range 2).biUnion fun b => laurelFiber M q a b

noncomputable def laurelBand (M : ℕ) (Q : Finset ℕ) := Q.biUnion (laurelBin M)

theorem laurel_bin (size : 3≤M) (cap : q≤M) : (laurelBin M q).card≤4 := by
  have step (a : ℕ) : ((range 2).biUnion fun b => laurelFiber M q a b).card≤2 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (s:=range 2) (fun b _ => laurel_fiber size cap a b)).trans
    rw [sum_const,smul_eq_mul,card_range,mul_one]
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range 2) (fun a _ => step a)).trans
  rw [sum_const,smul_eq_mul,card_range]

theorem laurel_card (size : 3≤M) (Q : Finset ℕ) (small : ∀q∈Q,q≤M) :
    (laurelBand M Q).card≤4*Q.card := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=Q) (fun q hq => laurel_bin size (small q hq))).trans
  rw [sum_const,smul_eq_mul,mul_comm]

theorem laurel_interval (M : ℕ) (Q : Finset ℕ) {e : ℕ} (hit : e∈laurelBand M Q) :
    100*M<e ∧ e≤200*M := by
  obtain ⟨q,_,mem⟩ := mem_biUnion.mp hit
  obtain ⟨a,_,mem⟩ := mem_biUnion.mp mem
  obtain ⟨b,_,mem⟩ := mem_biUnion.mp mem
  obtain ⟨le,_,c,_,sample⟩ := mem_filter.mp mem
  exact ⟨sample.1,Nat.lt_succ_iff.mp (mem_range.mp le)⟩

theorem laurel_mem {Q : Finset ℕ} (size : 7≤M) (lo : 100*M<e) (hi : e≤200*M)
    (df : d*f=2^e+1) (split : e=a+c) (lt : a<c)
    (ex : d+2^(c-a)*f=2*2^c+q) (two : 2^(c-a)*elmDistance f (2^a)^2+1=f*q)
    (cap : q≤M) (bound : 2^(c-a)≤2*q^2) (hit : q∈Q) : e∈laurelBand M Q := by
  have sm := laurel_short size cap bound
  have odd := acacia_odd two (by omega)
  have qp : 0<q := by have := Nat.odd_iff.mp odd;omega
  have link := laurel_square df split lt ex
  refine mem_biUnion.mpr ⟨q,hit,mem_biUnion.mpr
    ⟨if e≤150*M then 0 else 1,mem_range.mpr (by split <;> decide),mem_biUnion.mpr
      ⟨c%2,mem_range.mpr (by omega),mem_filter.mpr
        ⟨mem_range.mpr (by omega),rfl,c,rfl,lo,c-a,_,sm,by omega,laurel_odd odd link,
          laurel_lower qp (by omega) link,link⟩⟩⟩⟩

#print axioms laurel_bin
#print axioms laurel_card
#print axioms laurel_interval
#print axioms laurel_mem

end FiveSeedForest
