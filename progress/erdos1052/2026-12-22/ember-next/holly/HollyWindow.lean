import BeechDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem holly_window (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (width : q≤2^R) (room : 4*R+2*(j+1)+10≤u) (high : 2*j+5+w+128*r≤u)
    (size : q^(2*j+1)≤2^w) (step : 2^r=1+H)
    (sqx : q^(2*j+1)∣H^2*alderPoly (q^2) (2^u) (j+1))
    (period : ∀k : ℕ,0<k → k≤8 → ¬q^(2*j+1)∣k*(H*alderPoly (q^2) (2^u) (j+1))) :
    ∃b v : ℕ,f ≡ b [MOD 8*2^v] ∧ 2*2^v≤b ∧ b<3*2^v := by
  have odd := beech_odd eq (by omega)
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


theorem holly_expose (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (pos : 0<R) (high : 1040*R≤u) (width : q≤2^R) (index : j≤R+2)
    (size : q^(2*j+1)≤2^(4*R)) (cost : r≤8*R) (step : 2^r=1+H)
    (sqx : q^(2*j+1)∣H^2*alderPoly (q^2) (2^u) (j+1))
    (period : ∀k : ℕ,0<k → k≤8 → ¬q^(2*j+1)∣k*(H*alderPoly (q^2) (2^u) (j+1))) :
    ∃b v : ℕ,f ≡ b [MOD 8*2^v] ∧ 2*2^v≤b ∧ b<3*2^v := by
  exact holly_window nine eq width (by omega) (by omega) size step sqx period

theorem holly_size (qp : 0<q) (cap : q^h<2^r) (fit : 2*j+1≤4*h) :
    q^(2*j+1)≤2^(4*r) := by
  apply (Nat.pow_le_pow_right qp fit).trans
  rw [mul_comm 4 h,mul_comm 4 r,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left cap.le _

#print axioms holly_window
#print axioms holly_expose
#print axioms holly_size

end FiveSeedForest
