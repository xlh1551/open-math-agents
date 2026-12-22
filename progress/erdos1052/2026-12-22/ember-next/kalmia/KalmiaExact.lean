import KalmiaThree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def KalmiaExact (p r u q C : ℕ) : Prop :=
  (p%8=1 ∧ 2^(r/2+(u+3)/2)+q=1+2^u+2^r*C) ∨
  (p%8=3 ∧ q=1+2^u+2^r*C+2^(r/2+(u+3)/2))

theorem kalmia_exact (H : KalmiaSide e d j h u q C) (odd : Odd e) (large : 6≤e)
    (bad : e+15<4*h+Nat.log 2 e) (dv : 120*e∣d-1)
    (pp : p.Prime) (fac : e=p*r) (rr : 7≤r) (ur : 1≤u)
    (window : 2^(u+r)≤7*p) : KalmiaExact p r u q C := by
  obtain ⟨op,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  obtain ⟨pos,cap,_⟩ := kalmia_limit H
  obtain ⟨de,df,eight⟩ := jade_small_mod dv pos
  have dp := de.of_dvd (show p∣e from ⟨r,fac⟩)
  have three := df.of_dvd (show 3∣15 by decide)
  obtain ⟨left,right⟩ := kalmia_match H op orr fac three
  obtain ⟨xr,yr⟩ := kalmia_window (kalmia_small H bad (by omega)) fac window ur rr cap
  obtain ⟨xp,yp⟩ := kalmia_mod8 (C:=C) rr (kalmia_eight H odd large eight)
  have tn : 0<2^(r/2+(u+3)/2) := by positivity
  rcases jade_sign pp op with ⟨cl,sig⟩|⟨cl,sig⟩
  · have eq := kalmia_crt op (kalmia_pos H op orr fac dp sig) xp (by omega) (by omega)
    have := left eq
    exact Or.inl ⟨by omega,eq⟩
  have eq := kalmia_crt op (kalmia_neg H op orr fac dp sig) yp (by omega) yr
  have := right eq
  exact Or.inr ⟨by omega,eq⟩

#print axioms kalmia_exact

end FiveSeedForest
