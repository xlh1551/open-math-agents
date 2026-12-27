import AbutilonNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem abt_magnitude (pos : 0<p) (zp : 1≤Z) (mz : m≤8*Z^2) (rm : r≤m*p)
    (tt : t+1=2*k) (dd : D=2^k) (mm : M=2^t) (gg : G=2^(2*k-2))
    (ou : u%2=1) (hh : H=2^((u+1)/2)) (hp : 2*H≤p) (alt : C=1 ∨ C=2^u)
    (small : 16*q^2<2^u*(p*r)) (zero : a=0 ∨ b=0)
    (eq : M*q+D*H+p*b=M*(1+2^u)+C+p*a) : max a b≤G*Z*H := by
  have sq : H^2=2*2^u := by
    rw [hh,←pow_mul,show (u+1)/2*2=u+1 by omega,pow_succ']
  have qx := zph_small mz rm small sq
  have mg : M=2*G := by
    rw [mm,gg,←pow_succ',show 2*k-2+1=t by omega]
  have bl : 2≤2^u := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤u by omega)
  have ml : 2≤M := by
    rw [mm]
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤t by omega)
  have dm : D≤M := by
    rw [dd,mm]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : H≤2^u := by
    rw [hh]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cb : C≤2^u := by rcases alt with rfl|rfl <;> omega
  have cover : M+2^u≤M*2^u := by
    have step := Nat.mul_le_mul_right (2^u-1) ml
    have split : M*2^u=M*(2^u-1)+M := by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,show (2:ℕ)^u-1+1=2^u by omega]
    omega
  have lower : D*H≤M*(1+2^u)+C := by
    have base := Nat.mul_le_mul dm hl
    rw [mul_add,mul_one]
    omega
  have upper : M*(1+2^u)+C≤p*(G*Z*H) := calc
    _ ≤ 2*(M*2^u) := by rw [mul_add,mul_one]; omega
    _ = G*((2*H)*H) := by rw [mg,mul_assoc 2 H H,←pow_two H,sq]; ring
    _ ≤ G*(p*(Z*H)) :=
      Nat.mul_le_mul_left G (Nat.mul_le_mul hp (Nat.le_mul_of_pos_left H zp))
    _ = _ := by ring
  have qbound : M*q≤p*(G*Z*H) := calc
    _ = G*(2*q) := by rw [mg]; ring
    _ ≤ G*(p*(Z*H)) := Nat.mul_le_mul_left G qx.le
    _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ pos
  rcases zero with ha|hb
  · rw [ha,mul_zero] at eq
    rw [ha,max_eq_right (Nat.zero_le _)]
    omega
  rw [hb,mul_zero] at eq
  rw [hb,max_eq_left (Nat.zero_le _)]
  omega

theorem abt_coeff (pos : 0<p) (zp : 1≤Z) (mz : m≤8*Z^2) (rm : r≤m*p)
    (tt : t+1=2*k) (dd : D=2^k) (mm : M=2^t) (gg : G=2^(2*k-2))
    (ou : u%2=1) (hh : H=2^((u+1)/2)) (hp : 2*H≤p) (alt : C=1 ∨ C=2^u)
    (small : 16*q^2<2^u*(p*r)) (zero : a=0 ∨ b=0)
    (eq : M*q+D*H+p*b=M*(1+2^u)+C+p*a) :
    let R := max (m*D^2) (m*D+(m+t)*G*Z)*max C H
    m*D^2*C≤R ∧ m*D^2*H≤R ∧ (abtL m t D C H a b).natAbs≤R := by
  intro R
  let X := max C H
  have cx : C≤X := le_max_left _ _
  have hx : H≤X := le_max_right _ _
  have dp : 0<D := by rw [dd]; positivity
  have mag : max a b≤G*Z*X :=
    (abt_magnitude pos zp mz rm tt dd mm gg ou hh hp alt small zero eq).trans
      (Nat.mul_le_mul_left (G*Z) hx)
  have bound (K w : ℕ) (base : K≤m*D*X) (size : w≤G*Z*X) :
      K+(m+t)*w≤(m*D+(m+t)*G*Z)*X := calc
    _ ≤ m*D*X+(m+t)*(G*Z*X) := Nat.add_le_add base (Nat.mul_le_mul_left _ size)
    _ = _ := by ring
  have cle : m*C≤m*D*X := Nat.mul_le_mul (Nat.le_mul_of_pos_right m dp) cx
  have hle : m*D*H≤m*D*X := Nat.mul_le_mul_left _ hx
  have left := bound (m*C) a cle ((le_max_left a b).trans mag)
  have right := bound (m*D*H) b hle ((le_max_right a b).trans mag)
  refine ⟨Nat.mul_le_mul (le_max_left _ _) cx,Nat.mul_le_mul (le_max_left _ _) hx,?_⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_right X (le_max_right (m*D^2) (m*D+(m+t)*G*Z)))
  unfold abtL
  omega

#print axioms abt_magnitude
#print axioms abt_coeff

end FiveSeedForest
