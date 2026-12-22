import AconiteData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem aconite_split (legal : Ivy Y) (odd : z%2=1) (big : 1<z)
    (val : Y+2*W+z=2^h*(2*W)) (wp : W=2^l) (close : z^3≤2*W) :
    ∃ v t b k : ℕ, 4≤v ∧ 2^v=16*b ∧ t%2=1 ∧ z=1+2^v*t ∧ W=2^v*(8*k) := by
  have wl : 3≤l := by
    have q := Nat.pow_le_pow_left (show 3≤z by omega) 3
    have z3 := q.trans close
    have lb : 2^3≤2^l := by omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp lb
  have ed : 16∣2*W := by rw [wp,←pow_succ'];exact pow_dvd_pow 2 (show 4≤l+1 by omega)
  have fd := dvd_mul_of_dvd_right ed (2^h)
  have yy := yam_odd legal (by omega)
  have mod : 16∣z-1 := by omega
  obtain ⟨b,hb⟩ := mod
  obtain ⟨u,t,ot,ht⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b≠0)
  let v := 4+u
  have av : 2^v=16*2^u := by unfold v;rw [pow_add];rfl
  have zv : z=1+2^v*t := by rw [av,mul_assoc,←ht];omega
  have le : 2^v≤z := (Nat.le_mul_of_pos_right _ ot.pos).trans (by omega)
  have high := (Nat.pow_le_pow_left le 3).trans close
  rw [←pow_mul,wp,←pow_succ'] at high
  have vt := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp high
  refine ⟨v,t,2^u,2^(l-(v+3)),by unfold v;omega,av,Nat.odd_iff.mp ot,zv,?_⟩
  rw [wp,show 8=2^3 by decide,←pow_add,←pow_add]
  congr 1
  omega

theorem aconite_ones (iv : Ivy x) (h : x+1 ≡ 2^l [MOD 2^(l+1)]) : l%4=0 := by
  have eq : (x+1)%2^(l+1)=2^l := by
    rw [show (x+1)%2^(l+1)=2^l%2^(l+1) from h,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : l<l+1))]
  let y := (x+1)/2^(l+1)
  apply lantana_ones iv (y:=y)
  have id := Nat.mod_add_div (x+1) (2^(l+1))
  rw [eq] at id
  change 2^l + 2^(l+1)*y=x+1 at id
  rw [pow_succ] at id
  rw [←id]
  ring

theorem aconite_phase (iy : Ivy Y) (hi : 2^w∣Y+1+2^v*t)
    (ot : t%2=1) (vw : v<w) : v%4=0 := by
  have hv := (pow_dvd_pow 2 (show v+1≤w from vw)).trans hi
  have low : 2^v*t ≡ 2^v [MOD 2^(v+1)] := by
    rw [pow_succ]
    simpa using (show t ≡ 1 [MOD 2] from ot).mul_left' (2^v)
  apply aconite_ones iy
  apply low.add_right_cancel
  exact hv.modEq_zero_nat.trans (show 0 ≡ 2^v+2^v [MOD 2^(v+1)] by rw [pow_succ,←mul_two];exact (dvd_refl _).zero_modEq_nat)

#print axioms aconite_split
#print axioms aconite_ones
#print axioms aconite_phase

end FiveSeedForest
