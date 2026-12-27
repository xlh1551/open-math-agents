import AcrocliniumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_mag (pos : 0<p) (zp : 1≤Z) (mz : m+1≤8*Z^2) (rm : r≤(m+1)*p)
    (dp : 1≤D) (ou : u%2=1) (hh : H=2^((u+1)/2)) (hp : 2*D^2*H≤p)
    (alt : C=1 ∨ C=2^u) (small : 16*q^2<2^u*(p*r)) (zero : a=0 ∨ b=0)
    (eq : q+2*H*D+2*p*b=1+2^u+2*C*D^2+2*p*a) : 2*a≤Z*H ∧ 2*b≤H := by
  have sq : H^2=2*2^u := by
    rw [hh,←pow_mul,show (u+1)/2*2=u+1 by omega,pow_succ']
  have qx := zph_small mz rm small sq
  have bl : 2≤2^u := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤u by omega)
  have hl : 2≤H := by
    rw [hh]
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤(u+1)/2 by omega)
  have cb : C≤2^u := by rcases alt with rfl|rfl <;> omega
  have ds : D≤D^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right D dp
  have hd : 2*H*D≤p := calc
    _ ≤ 2*H*D^2 := Nat.mul_le_mul_left _ ds
    _ = 2*D^2*H := by ring
    _ ≤ _ := hp
  have twice : 2*(2*H*D)≤p*(Z*H) := calc
    _ ≤ 2*p := Nat.mul_le_mul_left 2 hd
    _ = p*2 := by rw [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left p (hl.trans (Nat.le_mul_of_pos_left H zp))
  have cap : 1+2^u+2*C*D^2≤p*H := calc
    _ ≤ 4*2^u*D^2 := by
      have dbl : 2*2^u≤2*2^u*D^2 := Nat.le_mul_of_pos_right _ (pow_pos dp 2)
      have edge : 2*C*D^2≤2*2^u*D^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 cb)
      rw [show 4*2^u*D^2=2*(2*2^u*D^2) by ring]
      omega
    _ = (2*D^2*H)*H := by rw [mul_assoc (2*D^2) H H,←pow_two H,sq]; ring
    _ ≤ _ := Nat.mul_le_mul_right H hp
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [show p*(2*a)=2*p*a by ring]
    rcases zero with ha|hb
    · simp only [ha,mul_zero,Nat.zero_le]
    rw [hb,mul_zero] at eq
    omega
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [show p*(2*b)=2*p*b by ring]
  rcases zero with ha|hb
  · rw [ha,mul_zero] at eq
    omega
  simp only [hb,mul_zero,Nat.zero_le]

#print axioms acr_mag

end FiveSeedForest
