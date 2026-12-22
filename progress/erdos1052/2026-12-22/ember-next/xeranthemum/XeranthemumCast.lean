import XeranthemumSigned

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xer_cast (side : KalmiaSide e d j h u q C) (dist : u=elmDistance e (2*j))
    (pos : 0<u) (fail : e+15<4*h+s)
    (sm : q<2^m) (scale : 2*m=u+(e+4-4*h)) :
    ∃ l, 4*(j-h)+2*l≤2*j+(u+s) ∧ CrocusBase j l (u+s) (j-h) ((2^j-d:ℕ):ℤ) q C := by
  obtain ⟨l,le,cc,eq,oq,hj,lo,hi,main⟩ := crocus_side side pos
  have qs : q^2≤2^(u+s) := by
    apply (Nat.pow_le_pow_left sm.le 2).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have qle : q≤2^(u+s) := sm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cp : C≤2^(u+s) := cc.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have mult : 2^l*C≤2^(u+s) := eq.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have width : 4*(j-h)+2*l≤2*j+(u+s) := by
    rcases side with ⟨rfl,H⟩|⟨rfl,x,a,rfl,H⟩
    · have := H.split
      omega
    rw [←pow_add] at eq
    have := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp eq.le
    have := H.split
    have := H.lt
    omega
  refine ⟨l,width,?_,?_,?_,?_,by positivity,?_,?_,by omega,?_,?_,?_⟩
  · exact_mod_cast lo
  · exact_mod_cast hi.le
  · unfold elmDistance at dist;omega
  · exact_mod_cast oq
  · rw [abs_of_nonneg (by positivity)];exact_mod_cast qle
  · rw [abs_of_nonneg (by positivity)];exact_mod_cast qs
  · rw [abs_of_nonneg (by positivity)];exact_mod_cast cp
  · rw [abs_of_nonneg (by positivity)];exact_mod_cast mult
  · exact_mod_cast main

#print axioms xer_cast

end FiveSeedForest
