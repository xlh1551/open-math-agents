import ProteaWitness

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

abbrev PrtCode := ℕ × ℕ × ℕ × ℕ × ℕ

def prtCodes (A K U : ℕ) :=
  range (A+K+1) ×ˢ (range (U+1) ×ˢ (range 2 ×ˢ (range 2 ×ˢ range (2^(K+3)))))

noncomputable def prtRow (A : ℕ) (z : PrtCode) :=
  (ndnFactors (4*A-1) (prtY z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)).image
    (fun r => (r-z.1)*r)

noncomputable def prtTail (A K U : ℕ) :=
  (prtCodes A K U).biUnion (prtRow A)

theorem prt_row_card (A : ℕ) (z : PrtCode) : (prtRow A z).card≤3 :=
  card_image_le.trans (ndn_factors_card _ _)

theorem prt_tail_card (A K U : ℕ) :
    (prtTail A K U).card≤96*(U+1)*(A+K+1)*2^K := by
  unfold prtTail
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=prtCodes A K U) (fun z _ => prt_row_card A z)).trans
  rw [sum_const,smul_eq_mul]
  unfold prtCodes
  simp only [card_product,card_range,pow_add]
  exact le_of_eq (by ring)

theorem prt_mem (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (near : p<r) (budget : 3*K+4≤2*A) (large : 2^A≤p)
    (le : elmDistance e (2*bayWidth d)≤U) (ub : U≤2*K)
    (win : elmDistance e (2*bayWidth d)+(r-p)≤A+K ∨ (2*bayWidth d≤e ∧ r-p≤A+K)) :
    e∈prtTail A K U := by
  obtain ⟨c,i,m,hc,hi,hm,pos,lt,dvd⟩ :=
    prt_witness bad pp rp fac near budget large (le.trans ub) win
  refine mem_biUnion.mpr ⟨(r-p,elmDistance e (2*bayWidth d),c,i,m),?_,?_⟩
  · unfold prtCodes
    simp only [mem_product,mem_range]
    omega
  have big : 2^(((4*A-1)+4)/4)≤r := by
    rw [show ((4*A-1)+4)/4=A by omega]
    omega
  have hit := ndn_mem_factors (U:=4*A-1) rp big dvd pos (by
    rw [show 4*A-1+1=4*A by omega]
    exact lt)
  unfold prtRow
  refine mem_image.mpr ⟨r,hit,?_⟩
  change (r-(r-p))*r=e
  rw [show r-(r-p)=p by omega,←fac]

theorem prt_small_log (budget : 3*K+4≤2*A) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (lt : p<2^A) (gap : r-p≤A+K) : Nat.log 2 e≤2*A := by
  have rt : r<2^(A+1) := by
    have := prt_gap budget
    rw [pow_succ]
    omega
  rw [fac]
  have hi := Nat.mul_lt_mul_of_lt_of_lt lt rt
  rw [←pow_add,show A+(A+1)=2*A+1 by omega] at hi
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.mul_pos pp.pos rp.pos).ne' hi)

#print axioms prt_row_card
#print axioms prt_tail_card
#print axioms prt_mem
#print axioms prt_small_log

end FiveSeedForest
