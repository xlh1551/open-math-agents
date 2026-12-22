import IvyCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

def ivyWidth (x : ℕ) := Nat.clog 2 (2*x)
def ivySize (x : ℕ) := 2^(6+(15*ivyWidth x+31)/32)

theorem ivy_width (x : ℕ) : 2*x≤2^ivyWidth x := Nat.le_pow_clog (by decide) _

theorem ivy_scale (pos : 0<x) : ivySize x^32≤2^253*x^15 := by
  have cap : 2^ivyWidth x<4*x := by
    have h : 1<2*x := by omega
    have fit := Nat.pow_pred_clog_lt_self (by decide : 1<2) h
    have low := Nat.clog_pos (by decide : 1<2) h
    unfold ivyWidth
    rw [←Nat.succ_pred_eq_of_pos low,pow_succ]
    omega
  unfold ivySize
  rw [←pow_mul]
  apply (Nat.pow_le_pow_right (by decide : 0<2)
    (show (6+(15*ivyWidth x+31)/32)*32≤223+ivyWidth x*15 by omega)).trans
  rw [pow_add,pow_mul]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap.le 15)).trans
  rw [mul_pow,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem ivy_size (x : ℕ) : 4*(ivyWords (ivyWidth x)).card≤ ivySize x := by
  apply (Nat.pow_le_pow_iff_left (by decide : (32:ℕ)≠0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (ivy_power (ivyWidth x))).trans
  unfold ivySize
  rw [←pow_mul,←pow_mul,show (4:ℕ)^32=2^64 by decide,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ivy_room (x : ℕ) : ivyWidth x+1≤ ivySize x := by
  have h := Nat.lt_two_pow_self (n:=ivyWidth x/3)
  unfold ivySize
  rw [pow_add]
  have := Nat.pow_le_pow_right (by decide : 0<2)
    (show ivyWidth x/3≤(15*ivyWidth x+31)/32 by omega)
  omega

theorem ivy_mono (le : b≤q) : ivySize b≤ ivySize q := by
  have fit : ivyWidth b≤ ivyWidth q := Nat.clog_mono_right _ (by omega)
  unfold ivySize
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ivy_odd (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (pos : 0<u) : Odd f := by
  have ev := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : u≠0)) (elmDistance f (2^a)^2)
  apply Nat.odd_iff.mpr
  by_contra! no
  have := dvd_mul_of_dvd_left (show 2∣f by omega) q
  omega

theorem ivy_return (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : HollyAvoid f) (legal : Ivy (f-1)) (big : 2*ivySize q≤u) :
    ∃r : ℕ,0<r ∧ r≤ ivySize q ∧ q∣2^r-1 ∧ u<1040*r*q := by
  have size := ivy_size q
  have room := ivy_room q
  obtain ⟨r,rp,rl,dv,cap⟩ := holly_complexity nine eq no
    (show q≤2^ivyWidth q by have := ivy_width q;omega) (ivyWords (ivyWidth q))
    (fun i ip _ => ivy_block legal (ivy_odd eq (by omega)) _ ip) (by omega)
  exact ⟨r,rp,by omega,dv,cap⟩

#print axioms ivy_width
#print axioms ivy_scale
#print axioms ivy_size
#print axioms ivy_room
#print axioms ivy_mono
#print axioms ivy_odd
#print axioms ivy_return

end FiveSeedForest
