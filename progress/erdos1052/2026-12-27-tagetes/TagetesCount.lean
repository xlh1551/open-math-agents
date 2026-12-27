import TagetesWitness

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

abbrev TgtCode := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def tgtCodes (Z A K U : ℕ) :=
  range ((A+K)/2) ×ˢ (range ((U+1)/2) ×ˢ (range 2 ×ˢ (range 2 ×ˢ (range 2 ×ˢ (range 2 ×ˢ range (tgtLimit Z A K))))))

noncomputable def tgtRow (m A : ℕ) (z : TgtCode) :=
  (sldFactors m A (tgtY m (2*z.1+1) (2*z.2.1+1) z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)).image
    (fun r => ((r-(2*z.1+1))/m)*r)

noncomputable def tgtTail (m Z A K U : ℕ) :=
  (tgtCodes Z A K U).biUnion (tgtRow m A)

theorem tgt_row_card (m A : ℕ) (z : TgtCode) : (tgtRow m A z).card≤5*m :=
  card_image_le.trans (sld_factors_card _ _ _)

theorem tgt_tail_sharp (m Z A K U : ℕ) :
    (tgtTail m Z A K U).card≤20*m*(U+1)*(A+K+1)*tgtLimit Z A K := by
  unfold tgtTail
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=tgtCodes Z A K U) (fun z _ => tgt_row_card m A z)).trans
  rw [sum_const,smul_eq_mul]
  unfold tgtCodes
  simp only [card_product,card_range]
  calc
    _ = 20*m*(2*((U+1)/2))*(2*((A+K)/2))*tgtLimit Z A K := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))

theorem tgt_tail_card (m Z A K U : ℕ) :
    (tgtTail m Z A K U).card≤20*m*Z*(U+1)*(A+K+1)*2^K := by
  apply (tgt_tail_sharp _ _ _ _ _).trans
  apply (Nat.mul_le_mul_left _ (tgt_limit_le Z A K)).trans
  exact le_of_eq (by ring)

theorem tgt_mem (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (ml : 4≤m) (em : Even m) (gap : r=m*p+g) (gp : 0<g)
    (rows : ¬8∣m ∨ m=8 ∨ m=16 ∨ m=24)
    (zm : Z≤m) (mz : m+1≤64*Z^2) (base : 7≤A) (ka : K≤A) (large : 2^A≤p)
    (le : elmDistance e (2*bayWidth d)≤U) (ub : U≤2*K)
    (win : elmDistance e (2*bayWidth d)+(m+g-1)≤A+K ∨
      (2*bayWidth d≤e ∧ m+g-1≤A+K)) :
    e∈tgtTail m Z A K U := by
  obtain ⟨c,i,x,y,l,hc,hi,hx,hy,hl,pos,lt,dvd⟩ :=
    tgt_witness bad pp rp fac ml em gap gp rows zm mz base ka large (le.trans ub) win
  have odd : Odd e := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    have := D.residue
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨_,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  have geq : 2*(g/2)+1=g := by
    have := Nat.even_iff.mp (em.mul_right p)
    have := Nat.odd_iff.mp orr
    omega
  let u := elmDistance e (2*bayWidth d)
  have ueq : 2*(u/2)+1=u := by
    have := Nat.odd_iff.mp odd
    unfold u elmDistance
    omega
  change u≤U at le
  refine mem_biUnion.mpr ⟨(g/2,u/2,c,i,x,y,l),?_,?_⟩
  · unfold tgtCodes
    simp only [mem_product,mem_range]
    omega
  have pr := Nat.le_mul_of_pos_left p (by omega : 0<m)
  have hit := sld_mem_factors (m:=m) (A:=A) rp (by omega) dvd pos lt
  unfold tgtRow
  simp only [geq,ueq]
  refine mem_image.mpr ⟨r,hit,?_⟩
  rw [show r-g=m*p by omega,Nat.mul_div_cancel_left _ (by omega : 0<m),←fac]

#print axioms tgt_row_card
#print axioms tgt_tail_sharp
#print axioms tgt_tail_card
#print axioms tgt_mem

end FiveSeedForest
