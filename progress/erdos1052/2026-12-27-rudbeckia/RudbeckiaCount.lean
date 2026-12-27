import RudbeckiaWitness

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M P N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def rdkCodes (K U : ℕ) :=
  range (K+1) ×ˢ (range (U+1) ×ˢ (range 2 ×ˢ
    (range 2 ×ˢ (range 2 ×ˢ (range 2 ×ˢ range (2^(K+1)))))))

noncomputable def rdkRow (A : ℕ) (z : QsnCode) :=
  (qsnFactors A (rdkY z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1
    z.2.2.2.2.2.2)).image (fun r => ((r+z.1)/2)*r)

noncomputable def rdkTail (A K U : ℕ) :=
  (rdkCodes K U).biUnion (rdkRow A)

theorem rdk_row_card (A : ℕ) (z : QsnCode) : (rdkRow A z).card≤7 :=
  card_image_le.trans (qsn_factors_card _ _)

theorem rdk_tail_card (A K U : ℕ) :
    (rdkTail A K U).card≤224*(U+1)*(K+1)*2^K := by
  unfold rdkTail
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=rdkCodes K U) (fun z _ => rdk_row_card A z)).trans
  rw [sum_const,smul_eq_mul]
  unfold rdkCodes
  simp only [card_product,card_range,pow_add]
  exact le_of_eq (by ring)

theorem rdk_mem (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (lt : p<r) (near : r<2*p) (base : 7≤A) (ka : K≤A) (large : 2^A≤p)
    (le : elmDistance e (2*bayWidth d)≤U)
    (win : elmDistance e (2*bayWidth d)+2*(2*p-r)≤2*K+1) :
    e∈rdkTail A K U := by
  obtain ⟨c,i,t,l,m,hc,hi,ht,hl,hm,pos,hiY,dvd⟩ :=
    rdk_witness bad pp rp fac lt near base ka large win
  refine mem_biUnion.mpr ⟨(2*p-r,elmDistance e (2*bayWidth d),c,i,t,l,m),?_,?_⟩
  · unfold rdkCodes
    simp only [mem_product,mem_range]
    omega
  have hit := qsn_mem_factors (A:=A) rp (by omega) dvd pos hiY
  unfold rdkRow
  refine mem_image.mpr ⟨r,hit,?_⟩
  change ((r+(2*p-r))/2)*r=e
  rw [show (r+(2*p-r))/2=p by omega,←fac]

theorem rdk_small_log (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (lt : p<2^A) (near : r<2*p) : Nat.log 2 e≤2*A := by
  have rt : r<2^(A+1) := by rw [pow_succ];omega
  rw [fac]
  have hi := Nat.mul_lt_mul_of_lt_of_lt lt rt
  rw [←pow_add,show A+(A+1)=2*A+1 by omega] at hi
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.mul_pos pp.pos rp.pos).ne' hi)

#print axioms rdk_row_card
#print axioms rdk_tail_card
#print axioms rdk_mem
#print axioms rdk_small_log

end FiveSeedForest
