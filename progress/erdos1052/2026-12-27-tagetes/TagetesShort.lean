import TagetesMagnitude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def tgtLimit (Z A K : ℕ) :=
  if Z=1 ∧ K+4≤A ∧ 3≤K then 3*2^(K-3) else Z*2^K

theorem tgt_limit_le (Z A K : ℕ) : tgtLimit Z A K≤Z*2^K := by
  unfold tgtLimit
  split
  · rename_i h
    have eq : 2^K=8*2^(K-3) := by
      rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(K-3)=K by omega]
    rw [h.1,one_mul,eq]
    omega
  exact le_rfl

theorem tgt_short (large : 2^A≤p) (mz : m+1≤64*Z^2)
    (gap : r=m*p+g) (gb : g≤A+K) (ub : u≤2*K)
    (ct : C*T^2≤2^(A+K)) (tt : T=2^(h/2)) (hb : h≤A+K) (hd : H≤2^K)
    (small : 16*q^2<2^u*(p*r)) (zero : a=0 ∨ b=0)
    (side : (E=2*H*T ∧ F=0) ∨ (E=0 ∧ F=2*H*T))
    (eq : q+E+8*p*b=1+2^u+2*C*T^2+F+8*p*a)
    (mag : max a b<Z*2^K) : max a b<tgtLimit Z A K := by
  unfold tgtLimit
  split
  · rename_i ok
    obtain ⟨ze,ka,kl⟩ := ok
    subst Z
    have gp : g≤p := gb.trans ((qsn_gap (by omega : K≤A)).trans large)
    have bl : 2^u≤(2^K)^2 := by
      rw [←pow_mul,mul_comm K]
      exact Nat.pow_le_pow_right (by decide) ub
    have qx := sld_small mz gap gp small bl
    rw [one_mul] at qx
    have dx : 2^(A+K)≤p*2^K := by rw [pow_add];exact Nat.mul_le_mul_right _ large
    have bx : 16*2^u≤2^(A+K) := by
      rw [show (16:ℕ)=2^4 by decide,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have td : 4*T≤2^A := by
      rw [tt,show (4:ℕ)=2^2 by decide,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hx : 4*(H*T)≤2^(A+K) := by
      rw [mul_comm H,←mul_assoc,pow_add]
      exact Nat.mul_le_mul td hd
    have bp : 0<(2:ℕ)^u := by positivity
    rw [mul_assoc 2 H] at side
    rw [mul_assoc 2 C,mul_assoc 8 p b,mul_assoc 8 p a] at eq
    have px : 8*(p*(3*2^(K-3)))=3*(p*2^K) := by
      have ee : (2:ℕ)^K=8*2^(K-3) := by
        rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(K-3)=K by omega]
      rw [ee]
      ring
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rcases zero with ha|hb'
    · rw [ha,mul_zero] at eq
      rw [ha,max_eq_right (Nat.zero_le _)]
      omega
    rw [hb',mul_zero] at eq
    rw [hb',max_eq_left (Nat.zero_le _)]
    omega
  exact mag

#print axioms tgt_limit_le
#print axioms tgt_short

end FiveSeedForest
