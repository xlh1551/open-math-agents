import XanthorhizaCodes
import XanthorhizaMod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem xrh_clip (vclip : v=min (elmDistance t u) (2*R)) (ot : t%2=1) (ou : u%2=1) :
    ∃ i : ℕ, i<2 ∧ xrhH i v ≡ 2^(t-u) [MOD 2^R] ∧ xrhV i v ≡ 2^(u-t) [MOD 2^R] ∧
      2^((v+3)/2) ≡ 2^(((t-u)+(u-t))/2+1) [MOD 2^R] := by
  obtain ⟨uv,ff⟩ := uro_clip vclip 0
  unfold elmDistance at uv ff
  rw [show 0/2+((t-u+(u-t))+3)/2=((t-u)+(u-t))/2+1 by omega] at ff
  rw [show 0/2+(v+3)/2=(v+3)/2 by omega] at ff
  by_cases le : t≤u
  · rw [Nat.sub_eq_zero_of_le le,zero_add] at uv
    refine ⟨0,by decide,?_,uv,ff⟩
    rw [Nat.sub_eq_zero_of_le le,pow_zero]
    exact Nat.ModEq.refl _
  rw [Nat.sub_eq_zero_of_le (by omega : u≤t),add_zero] at uv
  refine ⟨1,by decide,uv,?_,ff⟩
  rw [Nat.sub_eq_zero_of_le (by omega : u≤t),pow_zero]
  exact Nat.ModEq.refl _

theorem xrh_rebuild (side : KalmiaSide e d j h u q (2^u)) (width : R≤j) (dd : D ≡ d [MOD 2^R])
    (clip : v=min (elmDistance t u) (2*R)) (ot : t%2=1) (ou : u%2=1) (s : ℕ) :
    ∃ i : ℕ, i<2 ∧ xrhX i s t v D ≡ D*xrhLeft s (t-u) (u-t) q [MOD 2^R] ∧
      xrhY i s t v D ≡ D*xrhRight s (t-u) (u-t) u [MOD 2^R] := by
  have main : D^2+2^u ≡ D*q [MOD 2^R] := by
    rcases side with ⟨eq,_⟩|⟨_,f,a,rfl,high⟩
    · have lt := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤u by omega)
      omega
    exact ((dd.pow 2).add_right _).trans
      ((high.main.of_dvd (pow_dvd_pow 2 width)).trans (dd.mul_right q).symm)
  obtain ⟨i,hi,hh,vv,ff⟩ := xrh_clip clip ot ou
  have hu : (2:ℕ)^t*2^(u-t)=2^(t-u)*2^u := by
    rw [←pow_add,←pow_add,show t+(u-t)=t-u+u by omega]
  have pp := (hh.mul_right (D^2)).add (vv.mul_left (2^t))
  rw [hu,←mul_add] at pp
  have qq := pp.trans (main.mul_left (2^(t-u)))
  rw [mul_left_comm (2^(t-u)) D q] at qq
  have aa := (hh.add (vv.mul_left (2^t))).add vv
  rw [hu] at aa
  rw [show 2^(t-u)+2^(t-u)*2^u=2^(t-u)*(1+2^u) by rw [mul_add,mul_one]] at aa
  refine ⟨i,hi,?_⟩
  simp only [xrhX,xrhY,xrhLeft,xrhRight]
  split
  · rw [mul_add D _ (2^(t-u)*q)]
    exact ⟨(ff.mul_left D).add qq,aa.mul_left D⟩
  exact ⟨qq,(aa.add ff).mul_left D⟩

#print axioms xrh_clip
#print axioms xrh_rebuild

end FiveSeedForest
