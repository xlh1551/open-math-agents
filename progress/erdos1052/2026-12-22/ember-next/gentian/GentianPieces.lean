import GentianBudget

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℤ} {S : Finset ℕ}

theorem gt_lower (bad : PoppyBad e d) (large : 128≤Nat.log 2 e) (limit : p^2≤e)
    (supp : EhCount e d ((m+1)*p) r) (cnt : r≤m) :
    (Nat.log 2 e)^2≤32*Nat.log 2 (Nat.log 2 e)*m := by
  let s := Nat.log 2 e
  let t := Nat.log 2 s
  let g := e+4-4*bayHeight d
  let A := ehRoot s r
  have top : g≤s-12 := (ab_size bad rfl rfl (Nat.zero_le _) rfl).2.2.1
  have gg : Nat.log 2 g≤t := Nat.log_mono_right (by omega : g≤s)
  obtain ⟨lo,up,factor⟩ := gt_slots (rfl : t=Nat.log 2 s) large
  change s^2≤32*t*m
  by_contra! few
  have log : s≤15+(4*t-8)+Nat.log 2 g+4*A := supp.2.1 _ (gt_budget rfl large few limit)
  have frac := Nat.pow_le_pow_left (show s≤6*A by omega) 2
  have sqr : A^2≤(abSlots s+2)*m := by
    apply le_trans _ (Nat.mul_le_mul_left _ cnt)
    simpa only [A,ehRoot,sq] using Nat.sqrt_le ((abSlots s+2)*r)
  nlinarith only [frac,sqr,Nat.mul_le_mul_right m factor,few,Nat.zero_le (t*m)]

theorem gt_chain (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d)
    (large : 128≤Nat.log 2 e) (limit : p^2≤e)
    (wp : 1≤W) (odd : W%2=1) (size : |W|≤2^p) (chain : FgChain x W L m) :
    (Nat.log 2 e)^2≤20*Nat.log 2 (Nat.log 2 e)*m := by
  obtain ⟨r,cnt,supp⟩ := fg_support bad len which wp odd size chain
  exact (supp.2.2 large limit).trans (Nat.mul_le_mul_left _ cnt)

theorem gt_pieces (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d)
    (large : 128≤Nat.log 2 e) (limit : p^2≤e) (pieces : XerPieces x L p S) :
    (Nat.log 2 e)^2≤32*Nat.log 2 (Nat.log 2 e)*S.card := by
  obtain ⟨W,m,mc,wp,odd,size,chain⟩ := fg_chain pieces
  obtain ⟨r,cnt,supp⟩ := fg_support bad len which wp odd size chain
  exact (gt_lower bad large limit supp cnt).trans (Nat.mul_le_mul_left _ mc)

#print axioms gt_lower
#print axioms gt_chain
#print axioms gt_pieces

end FiveSeedForest
