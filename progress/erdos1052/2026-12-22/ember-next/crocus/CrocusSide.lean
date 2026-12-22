import CrocusSigned

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem crocus_side (side : KalmiaSide e d j h u q C)
    (pos : 0<u) :
    ∃ l, l≤u ∧ C≤2^u ∧ 2^l*C=2^u ∧ q%2=1 ∧ h≤j ∧
      2^(j-h)≤2^j-d ∧ 2^j-d<2^(j-h+2) ∧
      2^l*(2^j-d)^2+q*(2^j-d)+C=2^j*q := by
  rcases side with ⟨rfl,H⟩|⟨rfl,f,a,rfl,H⟩
  · refine ⟨u,le_rfl,by exact Nat.one_le_iff_ne_zero.mpr (by positivity),mul_one _,zinnia_odd H pos,H.ha,
      H.low,H.cap,?_⟩
    have eq := congrArg (fun t : ℕ => t*q) (Nat.sub_add_cancel H.below.le)
    linarith only [eq,H.first]
  · refine ⟨0,Nat.zero_le _,le_rfl,by simp,H.oq,H.hc,H.low,H.cap,?_⟩
    have eq := congrArg (fun t : ℕ => t*q) (Nat.sub_add_cancel H.below.le)
    rw [pow_zero,one_mul]
    linarith only [eq,H.first]

theorem crocus_cast (side : KalmiaSide e d j h u q C) (dist : u=elmDistance e (2*j))
    (pos : 0<u) (fail : e+15<4*h+s)
    (sm : q<2^m) (scale : 2*m=u+(e+4-4*h)) :
    ∃ l, CrocusBase j l (u+s) (j-h) ((2^j-d:ℕ):ℤ) q C := by
  obtain ⟨l,le,cc,eq,oq,hj,lo,hi,main⟩ := crocus_side side pos
  have qs : q^2≤2^(u+s) := by
    apply (Nat.pow_le_pow_left sm.le 2).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have qle : q≤2^(u+s) := sm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cp : C≤2^(u+s) := cc.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have mult : 2^l*C≤2^(u+s) := eq.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨l,?_,?_,?_,?_,by positivity,?_,?_,by omega,?_,?_,?_⟩
  · exact_mod_cast lo
  · exact_mod_cast hi.le
  · unfold elmDistance at dist;omega
  · exact_mod_cast oq
  · rw [abs_of_nonneg (by positivity)];exact_mod_cast qle
  · rw [abs_of_nonneg (by positivity)];exact_mod_cast qs
  · rw [abs_of_nonneg (by positivity)];exact_mod_cast cp
  · rw [abs_of_nonneg (by positivity)];exact_mod_cast mult
  · exact_mod_cast main

#print axioms crocus_side
#print axioms crocus_cast

end FiveSeedForest
