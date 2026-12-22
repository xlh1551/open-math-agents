import BeechData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem beech_odd (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (pos : 0<u) : Odd q := by
  have ev := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : u≠0)) (elmDistance f (2^a)^2)
  apply Nat.odd_iff.mpr
  by_contra! no
  have := dvd_mul_of_dvd_right (show 2∣q by omega) f
  omega

theorem beech_window (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (room : 4*q+2*(j+1)+10≤u) (high : 2*j+5+w+128*r≤u)
    (size : q^(2*j+1)≤2^w) (step : 2^r=1+H)
    (sqx : q^(2*j+1)∣H^2*alderPoly (q^2) (2^u) (j+1))
    (period : ∀k : ℕ,0<k → k≤8 → ¬q^(2*j+1)∣k*(H*alderPoly (q^2) (2^u) (j+1))) :
    ∃b v : ℕ,f ≡ b [MOD 8*2^v] ∧ 2*2^v≤b ∧ b<3*2^v := by
  have odd := beech_odd eq (by omega)
  have width := (Nat.lt_two_pow_self (n:=q)).le
  have scale : q^2≤2^u := (Nat.pow_le_pow_left width 2).trans
    (by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega))
  have ka : (j+1)*u≤a := by
    have depth := alder_depth eq odd (by omega) width (by omega) (Nat.succ_pos (j+1)) (by omega)
    have bound := Nat.mul_le_mul_left (j+1+1) room
    nlinarith only [depth,bound,room,Nat.zero_le (j+1)]
  apply beech_block (f:=f) odd.pow size step sqx period (hazel_size scale j) (by omega)
  intro i _ hi
  have le : i≤(j+1)*u := by rw [add_mul,one_mul];omega
  have m := alder_mod eq odd (Nat.succ_pos j) (le.trans ka) le
  rwa [show 2*(j+1)-1=2*j+1 by omega] at m

theorem beech_pattern (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (high : 1028*q^2≤u) :
    ∃b v : ℕ,f ≡ b [MOD 8*2^v] ∧ 2*2^v≤b ∧ b<3*2^v := by
  have vol : 9*q≤q^2 := by rw [sq];exact Nat.mul_le_mul_right _ nine
  have odd := beech_odd eq (by omega)
  obtain ⟨j,H,r,jq,cost,step,sqx,period⟩ := beech_data odd nine u
  have size : q^(2*j+1)≤2^(3*q^2) := by
    have mul := Nat.mul_le_mul_left q (show 2*j+1≤3*q by omega)
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=q)).le (2*j+1)).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (mul.trans (by rw [sq];exact le_of_eq (by ring)))
  exact beech_window nine eq (by omega) (by omega) size step sqx period

theorem beech_gap (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (no : ∀b v : ℕ,f ≡ b [MOD 8*2^v] → 2*2^v≤b → b<3*2^v → False) :
    u<1028*q^2 := by
  by_contra! high
  obtain ⟨b,v,hit,lo,hi⟩ := beech_pattern nine eq high
  exact no b v hit lo hi

#print axioms beech_odd
#print axioms beech_window
#print axioms beech_pattern
#print axioms beech_gap

end FiveSeedForest
