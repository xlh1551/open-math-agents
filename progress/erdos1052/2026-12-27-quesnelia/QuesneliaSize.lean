import ProteaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M P N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qsn_gap (ka : K≤A) : A+K≤2^A := by
  by_cases z : A=0
  · subst A;norm_num;omega
  have h := Nat.lt_two_pow_self (n:=A-1)
  have eq : (2:ℕ)^A=2*2^(A-1) := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤A)]
  omega

theorem qsn_quotient (ub : u≤2*K) (rt : r≤3*p)
    (small : 16*q^2<2^u*(p*r)) : q≤p*2^K := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  have h : 2^u*(p*r)≤3*(p*2^K)^2 := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ub)
      (Nat.mul_le_mul_left p rt)).trans
    rw [mul_comm 2 K,pow_mul]
    exact le_of_eq (by ring)
  omega

theorem qsn_shift (ka : K≤A) (gb : g≤A+K) (ub : u≤2*K)
    (tt : T=2^((g+1)/2)) (vv : V=2^((u+3)/2)) : V*T≤4*2^(A+K) := by
  rw [tt,vv,show (4:ℕ)=2^2 by decide,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem qsn_square (og : g%2=1) (tt : T=2^((g+1)/2)) : T^2=2^g*2 := by
  rw [tt,←pow_mul,show (g+1)/2*2=g+1 by omega,pow_succ]

theorem qsn_magnitude (ka : K≤A) (large : 2^A≤p) (gap : r=2*p+g)
    (gb : g≤A+K) (ub : u≤2*K) (og : g%2=1) (ct : C*2^g≤2^(A+K))
    (tt : T=2^((g+1)/2)) (vv : V=2^((u+3)/2)) (el : E≤V*T) (fl : F≤V*T)
    (small : 16*q^2<2^u*(p*r)) (zero : a=0 ∨ b=0)
    (eq : q+E+8*p*b=1+2^u+2*C*T^2+F+8*p*a) : max a b<2^(K+1) := by
  have lim := qsn_gap ka
  have qle := qsn_quotient ub (by omega : r≤3*p) small
  have shift := qsn_shift ka gb ub tt vv
  have ule : 2^u≤2^(A+K) := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0<(2:ℕ)^(A+K) := by positivity
  have le : 2^(A+K)≤p*2^K := by rw [pow_add];exact Nat.mul_le_mul_right _ large
  have nonneg : 0≤2^u := Nat.zero_le _
  rw [qsn_square og tt,show 2*C*(2^g*2)=4*(C*2^g) by ring,
      mul_assoc 8 p b,mul_assoc 8 p a] at eq
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  rw [pow_succ,←mul_assoc]
  rcases zero with ha|hb
  · rw [ha,mul_zero] at eq
    rw [ha,max_eq_right (Nat.zero_le _)]
    omega
  rw [hb,mul_zero] at eq
  rw [hb,max_eq_left (Nat.zero_le _)]
  omega


theorem qsn_major (base : 7≤A) (ka : K≤A) (gb : g≤A+K)
    (og : g%2=1) (tt : T=2^((g+1)/2)) (de : D=2^(A+K))
    (jl : x≤36*D*T) (wl : y≤36*D*T) (extra : z≤64*D^2*T^2) :
    x^2+y^2+z<2^(8*A) ∧ 2*x*y+z<2^(8*A) := by
  have ts : T^2≤2*D := by
    rw [de,qsn_square og tt,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) gb)
  have hp : 0<D := by rw [de];positivity
  have bound : 2*(36*D*T)^2+64*D^2*T^2<2^(8*A) := by
    calc
      _ = 2656*D^2*T^2 := by ring
      _ ≤ 2656*D^2*(2*D) := Nat.mul_le_mul_left _ ts
      _ = 5312*D^3 := by ring
      _ < 2^13*D^3 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2^(13+(A+K)*3) := by rw [de,←pow_mul,←pow_add]
      _ ≤ 2^(8*A) := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · apply lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
      (Nat.pow_le_pow_left jl 2) (Nat.pow_le_pow_left wl 2)) extra)
    rw [←two_mul]
    exact bound
  apply lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 jl) wl) extra)
  rw [mul_assoc,←pow_two]
  exact bound

theorem qsn_size (base : 7≤A) (ka : K≤A) (gb : g≤A+K) (ub : u≤2*K)
    (og : g%2=1) (ct : C*2^g≤2^(A+K)) (tt : T=2^((g+1)/2)) (vv : V=2^((u+3)/2))
    (el : E≤V*T) (fl : F≤V*T) (pl : P≤1) (nl : N≤1) (mag : max a b<2^(K+1)) :
    let J := 4*C*T^3+2*T*F+8*g*T*b+4*C*N
    let W := 2*T*E+8*g*T*a+4*C*P
    elmDistance (J^2+W^2+4*T*V^2*N) (2*J*W+4*T*V^2*P) < 2^(8*A) := by
  intro J W
  let D := 2^(A+K)
  have ht : 0<T := by rw [tt];positivity
  have cd : C≤D := (Nat.le_mul_of_pos_right C (by positivity : 0<2^g)).trans ct
  have v : V≤4*D := (Nat.le_mul_of_pos_right V ht).trans (qsn_shift ka gb ub tt vv)
  have cf (i : ℕ) (lo : i≤1) : 4*C*i≤4*(D*T) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul cd (lo.trans ht))
  have side (i : ℕ) (lo : i≤V*T) : 2*T*i≤8*(D*T) := by
    apply (Nat.mul_le_mul_left (2*T) (lo.trans (qsn_shift ka gb ub tt vv))).trans
    change 2*T*(4*D)≤8*(D*T)
    exact le_of_eq (by ring)
  have cubic : 4*C*T^3≤8*(D*T) := by
    rw [show 4*C*T^3=4*(C*T^2)*T by ring,qsn_square og tt,←mul_assoc C]
    apply (Nat.mul_le_mul_right T (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right 2 ct))).trans
    change 4*(D*2)*T≤8*(D*T)
    exact le_of_eq (by ring)
  have index (m : ℕ) (hi : m<2^(K+1)) : 8*g*T*m≤16*(D*T) := by
    rw [show 8*g*T*m=8*(g*m)*T by ring]
    apply (Nat.mul_le_mul_right T (Nat.mul_le_mul_left 8
      (Nat.mul_le_mul (gb.trans (qsn_gap ka)) hi.le))).trans
    unfold D
    rw [pow_succ 2 K,pow_add]
    exact le_of_eq (by ring)
  have extra (i : ℕ) (lo : i≤1) : 4*T*V^2*i≤64*D^2*T^2 := by
    rw [mul_right_comm (4*T),show 4*T*i=4*(T*i) by ring]
    have hi : T*i≤T^2 := by rw [pow_two];exact Nat.mul_le_mul_left _ (lo.trans ht)
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hi) (Nat.pow_le_pow_left v 2)).trans
    exact le_of_eq (by ring)
  have jl : J≤36*D*T := by
    have := side F fl
    have := cf N nl
    have := index b ((le_max_right _ _).trans_lt mag)
    unfold J
    rw [mul_assoc 36]
    omega
  have wl : W≤36*D*T := by
    have := side E el
    have := cf P pl
    have := index a ((le_max_left _ _).trans_lt mag)
    unfold W
    rw [mul_assoc 36]
    omega
  have left := (qsn_major base ka gb og tt rfl jl wl (extra N nl)).1
  have right := (qsn_major base ka gb og tt rfl jl wl (extra P pl)).2
  unfold elmDistance
  omega

#print axioms qsn_gap
#print axioms qsn_quotient
#print axioms qsn_shift
#print axioms qsn_square
#print axioms qsn_magnitude
#print axioms qsn_major
#print axioms qsn_size

end FiveSeedForest
