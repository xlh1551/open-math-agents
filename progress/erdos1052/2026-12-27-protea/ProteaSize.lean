import OncidiumDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem prt_gap (budget : 3*K+4≤2*A) : A+K≤2^A := by
  have h := Nat.lt_two_pow_self (n:=A-1)
  have eq : (2:ℕ)^A=2*2^(A-1) := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤A)]
  omega

theorem prt_shift (budget : 3*K+4≤2*A) (gb : g≤A+K) (ub : u≤2*K) :
    2^(g/2+(u+3)/2)≤2*2^(A+K) := by
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem prt_quotient (ub : u≤2*K) (rt : r≤2*p)
    (small : 16*q^2<2^u*(p*r)) : q≤p*2^K := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  have h : 2^u*(p*r)≤2*(p*2^K)^2 := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ub)
      (Nat.mul_le_mul_left p rt)).trans
    rw [mul_comm 2 K,pow_mul]
    exact le_of_eq (by ring)
  omega

theorem prt_magnitude (budget : 3*K+4≤2*A) (large : 2^A≤p) (gap : r=p+g)
    (gb : g≤A+K) (ub : u≤2*K) (ct : C*2^g≤2^(A+K)) (small : 16*q^2<2^u*(p*r))
    (zero : a=0 ∨ b=0) (eq : q+2^(g/2+(u+3)/2)+p*b=1+2^u+2*C*2^g+p*a) :
    max a b<2^(K+3) := by
  have lim := prt_gap budget
  have rt : r≤2*p := by omega
  have qle := prt_quotient ub rt small
  have up : 0<(2:ℕ)^u := by positivity
  have xv : 0<(2:ℕ)^(g/2+(u+3)/2) := by positivity
  have shift := prt_shift budget gb ub
  have ule : 2^u≤2^(A+K) := Nat.pow_le_pow_right (by decide) (by omega)
  have le : 2^(A+K)≤p*2^K := by rw [pow_add];exact Nat.mul_le_mul_right _ large
  have pos : 0<2^(A+K) := by positivity
  rw [mul_assoc 2 C] at eq
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  rw [pow_add 2 K 3,←mul_assoc]
  rcases zero with ha|hb
  · rw [ha,mul_zero] at eq
    rw [ha,max_eq_right (Nat.zero_le _)]
    omega
  rw [hb,mul_zero] at eq
  rw [hb,max_eq_left (Nat.zero_le _)]
  omega

theorem prt_size (budget : 3*K+4≤2*A) (gb : g≤A+K) (ub : u≤2*K)
    (ct : C*2^g≤2^(A+K)) (mag : max a b<2^(K+3)) :
    elmDistance (g*2^g*a+2^(g/2+(u+3)/2)*2^g+2*C)
      (g*2^g*b+2*C*(2^g)^2+2^(g/2+(u+3)/2)) < 2^(4*A) := by
  let D := 2^(A+K)
  let X := 2^(g/2+(u+3)/2)
  have hp : 0<D := by unfold D;positivity
  have gD : g≤D := gb.trans (Nat.lt_two_pow_self.le)
  have tg : 2^g≤D := Nat.pow_le_pow_right (by decide) gb
  have cD : C≤D := (Nat.le_mul_of_pos_right C (by positivity : 0<2^g)).trans ct
  have xp : 0<X := by unfold X;positivity
  have xD : X≤2*D := prt_shift budget gb ub
  have sq : D≤D^2 := by rw [sq];exact Nat.le_mul_of_pos_right D hp
  have first (m : ℕ) (lt : m<2^(K+3)) : g*2^g*m≤D^2*2^(K+3) := by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul gD tg) lt.le
  have ca : X*2^g≤2*D^2 := by
    apply (Nat.mul_le_mul xD tg).trans
    exact le_of_eq (by ring)
  have cb : 2*C*(2^g)^2≤2*D^2 := by
    rw [show 2*C*(2^g)^2=2*(C*2^g)*2^g by ring]
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ct) tg).trans
    change 2*D*D≤2*D^2
    exact le_of_eq (by ring)
  have all : D^2*2^(K+3)+4*D^2<2^(4*A) := by
    calc
      _ = D^2*(2^(K+3)+4) := by ring
      _ < D^2*2^(K+4) := by
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 3≤K+3 by omega)
        rw [show K+4=K+3+1 by omega,pow_succ 2 (K+3)]
        omega
      _ = 2^((A+K)*2+(K+4)) := by unfold D;rw [←pow_mul,←pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ := first a (lt_of_le_of_lt (le_max_left _ _) mag)
  have h₂ := first b (lt_of_le_of_lt (le_max_right _ _) mag)
  change elmDistance (g*2^g*a+X*2^g+2*C) (g*2^g*b+2*C*(2^g)^2+X) < 2^(4*A)
  unfold elmDistance
  omega

#print axioms prt_gap
#print axioms prt_shift
#print axioms prt_quotient
#print axioms prt_magnitude
#print axioms prt_size

end FiveSeedForest
