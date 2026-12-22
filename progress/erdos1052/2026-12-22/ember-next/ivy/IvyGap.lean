import IvySample

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem ivy_small_denominator (pos : 0<b) (le : b≤ ivySize b^2) : b≤2^253 := by
  have step := Nat.pow_le_pow_left le 16
  rw [←pow_mul,show 2*16=32 by decide] at step
  have lim := step.trans (ivy_scale pos)
  rw [show b^16=b*b^15 by ring] at lim
  exact Nat.le_of_mul_le_mul_right lim (by positivity)

theorem ivy_denominator (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (legal : Ivy (f-1)) (base : 2^r=1+q*t) (le : r≤ ivySize q)
    (high : 20*ivySize q^2≤u) :
    ∃b : ℕ,0<b ∧ b≤2^253 ∧ q∣b*t^2 := by
  have ex : ∃b : ℕ,0<b ∧ q∣b*t^2 := ⟨q,by omega,dvd_mul_right _ _⟩
  let b := Nat.find ex
  have ok : 0<b ∧ q∣b*t^2 := Nat.find_spec ex
  have bound : b≤q := Nat.find_min' ex ⟨by omega,dvd_mul_right _ _⟩
  have width : q≤2^ivyWidth q := by have := ivy_width q;omega
  have room := ivy_room q
  have slots := ivy_room b
  have mono := ivy_mono bound
  have big : ivySize q≤ ivySize q^2 := by
    rw [sq];exact Nat.le_mul_of_pos_right _ (by omega)
  have mult : r*ivySize b≤ ivySize q^2 := by rw [sq];exact Nat.mul_le_mul le mono
  obtain ⟨d,dp,dl,dv⟩ := ivy_rectangle nine eq legal base ok.1 ok.2 width (by omega)
    (ivy_width b) (ivy_size b) (by omega) (by omega)
  have little : b≤d := Nat.find_min' ex ⟨dp,dv⟩
  exact ⟨b,ok.1,ivy_small_denominator ok.1 (little.trans dl),ok.2⟩

theorem ivy_gap_bound (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : HollyAvoid f) (legal : Ivy (f-1)) : u<2^264*ivySize q^2 := by
  have room := ivy_room q
  have big : ivySize q≤ ivySize q^2 := by
    rw [sq];exact Nat.le_mul_of_pos_right _ (by omega)
  by_cases high : 20*ivySize q^2≤u
  · obtain ⟨r,rp,rl,⟨t,ht⟩,_⟩ := ivy_return nine eq no legal (by omega)
    have lt : 1<2^r := one_lt_pow₀ (by decide) rp.ne'
    have link : 2^r=1+q*t := by omega
    obtain ⟨b,bp,bl,dv⟩ := ivy_denominator nine eq legal link rl high
    have bound := ivy_gap nine eq no rp link bp dv
    have step := Nat.mul_le_mul (rl.trans big) bl
    rw [mul_comm (ivySize q^2)] at step
    omega
  omega

theorem ivy_sublinear (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : HollyAvoid f) (legal : Ivy (f-1)) : u^16<2^4477*q^15 := by
  have bound := Nat.pow_lt_pow_left (ivy_gap_bound nine eq no legal) (by decide : 16≠0)
  rw [mul_pow,←pow_mul,←pow_mul,show 2*16=32 by decide] at bound
  apply bound.trans_le
  apply (Nat.mul_le_mul_left _ (ivy_scale (by omega : 0<q))).trans
  rw [←mul_assoc,←pow_add]

#print axioms ivy_small_denominator
#print axioms ivy_denominator
#print axioms ivy_gap_bound
#print axioms ivy_sublinear

end FiveSeedForest
