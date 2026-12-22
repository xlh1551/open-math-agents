import YamNext

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem yam_odd (legal : Ivy Y) (odd : Y%2=1) : Y%16=15 := by
  cases legal <;> omega

theorem yam_split (legal : Ivy Y) (odd : z%2=1) (big : 1<z)
    (val : Y+2*W+z=2^h*(2*W)) (wp : W=2^l) (close : z^4≤W) :
    ∃ v t b k : ℕ, 2^v=16*b ∧ t%2=1 ∧ z=1+2^v*t ∧ W=2^v*(8*k) := by
  have wl : 4≤l := by
    have le := (Nat.pow_le_pow_left big 4).trans close
    rw [wp] at le
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le
  have wd : 16∣W := by rw [wp];exact pow_dvd_pow 2 wl
  have ed := dvd_mul_of_dvd_right wd 2
  have fd := dvd_mul_of_dvd_right ed (2^h)
  have yy := yam_odd legal (by omega)
  have mod : 16∣z-1 := by omega
  obtain ⟨b,hb⟩ := mod
  obtain ⟨u,t,ot,ht⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b≠0)
  let v := 4+u
  have av : 2^v=16*2^u := by unfold v;rw [pow_add];rfl
  have zv : z=1+2^v*t := by rw [av,mul_assoc,←ht];omega
  have le : 2^v≤z := (Nat.le_mul_of_pos_right _ ot.pos).trans (by omega)
  have high := (Nat.pow_le_pow_left le 4).trans close
  rw [←pow_mul,wp] at high
  have vt := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp high
  refine ⟨v,t,2^u,2^(l-(v+3)),av,Nat.odd_iff.mp ot,zv,?_⟩
  rw [wp,show 8=2^3 by decide,←pow_add,←pow_add]
  congr 1
  omega

#print axioms yam_odd
#print axioms yam_split

end FiveSeedForest
