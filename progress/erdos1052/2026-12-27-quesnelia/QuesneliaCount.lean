import QuesneliaWitness
import QuesneliaFactors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M P N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

abbrev QsnCode := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def qsnCodes (A K U : ℕ) :=
  range (A+K+1) ×ˢ (range (U+1) ×ˢ (range 2 ×ˢ
    (range 2 ×ˢ (range 2 ×ˢ (range 2 ×ˢ range (2^(K+1)))))))

noncomputable def qsnRow (A : ℕ) (z : QsnCode) :=
  (qsnFactors A (qsnY z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1
    z.2.2.2.2.2.2)).image (fun r => ((r-z.1)/2)*r)

noncomputable def qsnTail (A K U : ℕ) :=
  (qsnCodes A K U).biUnion (qsnRow A)

theorem qsn_row_card (A : ℕ) (z : QsnCode) : (qsnRow A z).card≤7 :=
  card_image_le.trans (qsn_factors_card _ _)

theorem qsn_tail_card (A K U : ℕ) :
    (qsnTail A K U).card≤224*(U+1)*(A+K+1)*2^K := by
  unfold qsnTail
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=qsnCodes A K U) (fun z _ => qsn_row_card A z)).trans
  rw [sum_const,smul_eq_mul]
  unfold qsnCodes
  simp only [card_product,card_range,pow_add]
  exact le_of_eq (by ring)

theorem qsn_mem (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (near : 2*p<r) (base : 7≤A) (ka : K≤A) (large : 2^A≤p)
    (le : elmDistance e (2*bayWidth d)≤U) (ub : U≤2*K)
    (win : elmDistance e (2*bayWidth d)+(r-2*p)≤A+K ∨ (2*bayWidth d≤e ∧ r-2*p≤A+K)) :
    e∈qsnTail A K U := by
  obtain ⟨c,i,t,l,m,hc,hi,ht,hl,hm,pos,lt,dvd⟩ :=
    qsn_witness bad pp rp fac near base ka large (le.trans ub) win
  refine mem_biUnion.mpr ⟨(r-2*p,elmDistance e (2*bayWidth d),c,i,t,l,m),?_,?_⟩
  · unfold qsnCodes
    simp only [mem_product,mem_range]
    omega
  have hit := qsn_mem_factors (A:=A) rp (by omega) dvd pos lt
  unfold qsnRow
  refine mem_image.mpr ⟨r,hit,?_⟩
  change ((r-(r-2*p))/2)*r=e
  rw [show (r-(r-2*p))/2=p by omega,←fac]

#print axioms qsn_row_card
#print axioms qsn_tail_card
#print axioms qsn_mem

end FiveSeedForest
