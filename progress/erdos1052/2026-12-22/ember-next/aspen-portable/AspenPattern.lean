import AspenLinear

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem aspen_size (nine : 9≤q) : 9*q≤q^5 := by
  have low := Nat.mul_le_mul_right q nine
  rw [←sq] at low
  exact low.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem aspen_room (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (high : 7*q^5≤u) (le : L≤3*q^5) :
    Odd q ∧ L≤u ∧ L*u≤a ∧ q^2≤2^u := by
  have volume := aspen_size nine
  have room : 4*q+2*L+10≤u := by omega
  have odd : Odd q := by
    have ev := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : u≠0)) (elmDistance f (2^a)^2)
    apply Nat.odd_iff.mpr
    by_contra! no
    have := dvd_mul_of_dvd_right (show 2∣q by omega) f
    omega
  have width := (Nat.lt_two_pow_self (n:=q)).le
  refine ⟨odd,by omega,?_,?_⟩
  · have depth := alder_depth eq odd (by omega) width (by omega) (Nat.succ_pos L) (by omega)
    have bound := Nat.mul_le_mul_left (L+1) room
    nlinarith only [depth,bound,room,Nat.zero_le L]
  exact (Nat.pow_le_pow_left width 2).trans (by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega))

theorem aspen_pattern (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (high : 7*q^5≤u) :
    ∃b v : ℕ,f ≡ b [MOD 8*2^v] ∧ 2*2^v≤b ∧ b<3*2^v := by
  obtain ⟨odd,low,room,scale⟩ := aspen_room nine eq high (le_refl _)
  obtain ⟨j,H,r,D,jq,pos,cost,step,miss,hit,sqx⟩ := aspen_data odd nine u
  have volume := aspen_size nine
  have bound : 2*j+5+r*D≤3*q^5 := by omega
  apply aspen_block (f:=f) (N:=q^(2*j+1)) odd rfl pos step miss hit sqx
    (hazel_size scale j) (by omega)
  intro i il
  have extra := Nat.mul_le_mul_left r il.le
  have le : j*u+(2*j+5)+r*i≤(j+1)*u := by rw [add_mul,one_mul];omega
  have ka := le.trans ((Nat.mul_le_mul_right u (show j+1≤3*q^5 by omega)).trans room)
  have m := alder_mod eq odd (Nat.succ_pos j) ka le
  rwa [show 2*(j+1)-1=2*j+1 by omega] at m

theorem aspen_gap (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : ∀b v : ℕ,f ≡ b [MOD 8*2^v] → 2*2^v≤b → b<3*2^v → False) :
    u<7*q^5 := by
  by_contra! high
  obtain ⟨b,v,hit,lo,hi⟩ := aspen_pattern nine eq high
  exact no b v hit lo hi

#print axioms aspen_size
#print axioms aspen_room
#print axioms aspen_pattern
#print axioms aspen_gap

end FiveSeedForest
