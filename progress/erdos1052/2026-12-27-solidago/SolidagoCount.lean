import SolidagoWitness
import SolidagoFactors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def sldCodes (Z A K U : ℕ) :=
  range ((A+K)/2) ×ˢ (range ((U+1)/2) ×ˢ (range 2 ×ˢ (range 2 ×ˢ range (Z*2^K))))

noncomputable def sldRow (m A : ℕ) (z : PrtCode) :=
  (sldFactors m A (sldY m (2*z.1) (2*z.2.1+1) z.2.2.1 z.2.2.2.1 z.2.2.2.2)).image
    (fun r => ((r-2*z.1)/m)*r)

noncomputable def sldTail (m Z A K U : ℕ) :=
  (sldCodes Z A K U).biUnion (sldRow m A)

theorem sld_row_card (m A : ℕ) (z : PrtCode) : (sldRow m A z).card≤5*m :=
  card_image_le.trans (sld_factors_card _ _ _)

theorem sld_tail_card (m Z A K U : ℕ) :
    (sldTail m Z A K U).card≤5*m*Z*(U+1)*(A+K+1)*2^K := by
  unfold sldTail
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=sldCodes Z A K U) (fun z _ => sld_row_card m A z)).trans
  rw [sum_const,smul_eq_mul]
  unfold sldCodes
  simp only [card_product,card_range]
  calc
    _ = 5*m*Z*(2*((U+1)/2))*(2*((A+K)/2))*2^K := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))

theorem sld_mem (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (ml : 3≤m) (om : Odd m) (gap : r=m*p+g) (gp : 0<g)
    (zm : Z≤m) (mz : m+1≤64*Z^2) (base : 7≤A) (ka : K≤A) (large : 2^A≤p)
    (le : elmDistance e (2*bayWidth d)≤U) (ub : U≤2*K)
    (win : elmDistance e (2*bayWidth d)+(m+g-1)≤A+K ∨
      (2*bayWidth d≤e ∧ m+g-1≤A+K)) :
    e∈sldTail m Z A K U := by
  obtain ⟨c,i,l,hc,hi,hl,pos,lt,dvd⟩ :=
    sld_witness bad pp rp fac ml om gap gp zm mz base ka large (le.trans ub) win
  have odd : Odd e := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    have := D.residue
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨op,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  have geq : 2*(g/2)=g := by
    have := Nat.odd_iff.mp (om.mul op)
    have := Nat.odd_iff.mp orr
    omega
  let u := elmDistance e (2*bayWidth d)
  have ueq : 2*(u/2)+1=u := by
    have := Nat.odd_iff.mp odd
    unfold u elmDistance
    omega
  change u≤U at le
  refine mem_biUnion.mpr ⟨(g/2,u/2,c,i,l),?_,?_⟩
  · unfold sldCodes
    simp only [mem_product,mem_range]
    omega
  have pr := Nat.le_mul_of_pos_left p (by omega : 0<m)
  have hit := sld_mem_factors (m:=m) (A:=A) rp (by omega) dvd pos lt
  unfold sldRow
  simp only [geq,ueq]
  refine mem_image.mpr ⟨r,hit,?_⟩
  rw [show r-g=m*p by omega,Nat.mul_div_cancel_left _ (by omega : 0<m),←fac]

#print axioms sld_row_card
#print axioms sld_tail_card
#print axioms sld_mem

end FiveSeedForest
