import RudbeckiaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sld_small (mz : m+1≤64*Z^2) (gap : r=m*p+g)
    (gp : g≤p) (small : 16*q^2<B*(p*r)) (bl : B≤X^2) : q<2*(p*(Z*X)) := by
  have rt : r≤64*Z^2*p := by
    rw [gap]
    apply le_trans _ (Nat.mul_le_mul_right p mz)
    rw [add_mul,one_mul]
    omega
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a:=16)
  apply small.trans_le
  apply (Nat.mul_le_mul bl (Nat.mul_le_mul_left _ rt)).trans
  exact le_of_eq (by ring)

theorem sld_magnitude (ka : K≤A) (large : 2^A≤p) (zm : Z≤m) (mz : m+1≤64*Z^2)
    (gap : r=m*p+g) (gb : g≤A+K) (ub : u≤2*K) (ou : u%2=1)
    (ct : C*T^2≤2^(A+K)) (tp : 4≤T) (td : T≤2^A) (hh : H=2^((u+1)/2))
    (small : 16*q^2<2^u*(p*r)) (zero : a=0 ∨ b=0)
    (eq : q+2*H*T+8*p*b=1+2^u+2*C*T^2+8*p*a) :
    max a b<Z*2^K ∧ (C=2^u → 4*a<m*C) := by
  have gp : g≤p := gb.trans ((qsn_gap ka).trans large)
  have bp : 0<(2:ℕ)^u := by positivity
  have zp : 0<Z := by by_contra! no;rw [show Z=0 by omega] at mz;norm_num at mz
  have bl : 2^u≤(2^K)^2 := by
    rw [←pow_mul,mul_comm K]
    exact Nat.pow_le_pow_right (by decide) ub
  have qx := sld_small mz gap gp small bl
  have hd : H≤2^K := by rw [hh];exact Nat.pow_le_pow_right (by decide) (by omega)
  have dx : 2^(A+K)≤p*(Z*2^K) := by
    rw [pow_add]
    exact Nat.mul_le_mul large (Nat.le_mul_of_pos_left _ zp)
  have bx : 2^u≤2^(A+K) := Nat.pow_le_pow_right (by decide) (by omega)
  have ax : 0<2^(A+K) := by positivity
  have hx : H*T≤2^(A+K) := by rw [mul_comm,pow_add];exact Nat.mul_le_mul td hd
  rw [mul_assoc 2 H,mul_assoc 2 C,mul_assoc 8 p b,mul_assoc 8 p a] at eq
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rcases zero with ha|hb
    · rw [ha,mul_zero] at eq
      rw [ha,max_eq_right (Nat.zero_le _)]
      omega
    rw [hb,mul_zero] at eq
    rw [hb,max_eq_left (Nat.zero_le _)]
    omega
  intro high
  have cp : 0<C := high.symm ▸ bp
  have cl : 2^u≤C^2 := by rw [high,pow_two];exact Nat.le_mul_of_pos_left _ bp
  have qc := sld_small mz gap gp small cl
  have upper : H*T≤C*T^2 := by
    apply Nat.mul_le_mul
    · rw [high,hh]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have mc := Nat.mul_le_mul_left p (Nat.mul_le_mul_right C zm)
  rcases zero with ha|hb
  · rw [ha,mul_zero]
    exact Nat.mul_pos (zp.trans_le zm) cp
  rw [hb,mul_zero] at eq
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  rw [mul_left_comm p 4]
  omega

#print axioms sld_small
#print axioms sld_magnitude

end FiveSeedForest
