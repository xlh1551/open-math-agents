import IvyGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem ivy_limit (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (side : 100*q<e → e≤4*2^u+q+4 ∧ HollyAvoid f ∧ (q≤2^u → Ivy (f-1)))
    (high : 2^s≤e) : s^16<2^4493*q^15 := by
  have room := ivy_room q
  have big : ivySize q≤ ivySize q^2 := by
    rw [sq];exact Nat.le_mul_of_pos_right _ (by omega)
  let M := 2^264*ivySize q^2
  have cap : q≤2^M := by
    have := ivy_width q
    exact (show q≤2^ivyWidth q by omega).trans
      (Nat.pow_le_pow_right (by decide) (by unfold M;omega))
  have upper : e≤100*2^M := by
    by_cases wide : 100*q<e
    · obtain ⟨fit,no,rule⟩ := side wide
      by_cases scale : q≤2^u
      · have le : u<M := ivy_gap_bound nine eq no (rule scale)
        have := Nat.pow_le_pow_right (by decide : 0<2) le.le
        omega
      omega
    omega
  have bound : s<2^265*ivySize q^2 := by
    have depth : 2^s<2^(M+7) := by rw [pow_add];omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp depth
    unfold M at this
    omega
  have fit := Nat.pow_lt_pow_left bound (by decide : 16≠0)
  rw [mul_pow,←pow_mul,←pow_mul,show 2*16=32 by decide] at fit
  apply fit.trans_le
  apply (Nat.mul_le_mul_left _ (ivy_scale (by omega : 0<q))).trans
  rw [←mul_assoc,←pow_add]

theorem ivy_large (high : 2^s≤e) (upper : e<2*c)
    (scale : 2^4493*(2*L+2)^15≤s^16) : 4*L<2^c := by
  have low : 6≤s := by
    by_contra! small
    have := Nat.pow_le_pow_left (show s≤6 by omega) 16
    have := Nat.pow_le_pow_left (by omega : 1≤2*L+2) 15
    omega
  have le : 2*L+2≤s^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : (15:ℕ)≠0)).mp
    rw [←pow_mul]
    have := Nat.pow_le_pow_right (by omega : 0<s) (by decide : 16≤2*15)
    omega
  have wide : 2*s+2≤c := by
    have := Nat.lt_two_pow_self (n:=s-3)
    have step : 2^s=2^(s-3)*8 := by rw [show 8=2^3 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
    omega
  have max := Nat.pow_le_pow_right (by decide : 0<2) wide
  rw [pow_add,mul_comm 2 s,pow_mul] at max
  have := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=s)).le 2
  omega

#print axioms ivy_limit
#print axioms ivy_large

end FiveSeedForest
