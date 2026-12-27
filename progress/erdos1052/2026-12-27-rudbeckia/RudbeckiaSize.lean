import QuesneliaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M P N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rdk_quotient (ou : u%2=1) (rt : r<2*p) (small : 16*q^2<2^u*(p*r)) :
    4*q<p*2^((u+1)/2) := by
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  calc
    _ = 16*q^2 := by ring
    _ < 2^u*(p*r) := small
    _ ≤ 2^u*(p*(2*p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rt.le)
    _ = _ := by
      rw [mul_pow p,←pow_mul,show (u+1)/2*2=u+1 by omega,pow_succ]
      ring

theorem rdk_scale (win : u+2*g≤2*K+1) (og : g%2=1) (ou : u%2=1)
    (tt : T=2^(g/2)) (vv : V=2^((u+3)/2)) :
    T^2*2^((u+1)/2)≤2^K ∧ 2*(T^2*2^u)≤(2^K)^2 ∧ V*T≤2*2^K ∧ T^2≤2^K ∧ V≤2*2^K := by
  rw [tt,vv,←pow_mul,←pow_add,←pow_add,←pow_succ',←pow_mul,←pow_add,←pow_succ']
  refine ⟨?_,?_,?_,?_,?_⟩ <;> exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rdk_magnitude (base : 7≤A) (ka : K≤A) (large : 2^A≤p)
    (win : u+2*g≤2*K+1) (og : g%2=1) (ou : u%2=1) (ct : C≤2^u)
    (tt : T=2^(g/2)) (vv : V=2^((u+3)/2)) (el : E≤V*T) (fl : F≤V*T)
    (ql : 4*q<p*2^((u+1)/2)) (zero : a=0 ∨ b=0)
    (eq : T^2*q+E+p*b=T^2*(1+2^u)+2*C+F+p*a) : max a b<2^(K+1) := by
  obtain ⟨bound,sq,vt,ts,_⟩ := rdk_scale win og ou tt vv
  have tp : 0<T^2 := by rw [tt];positivity
  have hq : 4*(T^2*q)<p*2^K := by
    calc
      _ = T^2*(4*q) := by ring
      _ < T^2*(p*2^((u+1)/2)) := Nat.mul_lt_mul_of_pos_left ql tp
      _ = p*(T^2*2^((u+1)/2)) := by ring
      _ ≤ p*2^K := Nat.mul_le_mul_left _ bound
  have cb : C≤T^2*2^u := ct.trans (Nat.le_mul_of_pos_left _ tp)
  have big : 128≤p := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) base).trans large
  have ample : 128*2^K≤p*2^K := Nat.mul_le_mul_right _ big
  have ml : (2^K)^2≤p*2^K := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) ka).trans large)
  have mp : 0<(2:ℕ)^K := by positivity
  have bp : 0<(2:ℕ)^u := by positivity
  rw [mul_add,mul_one] at eq
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  rw [pow_succ,←mul_assoc]
  rcases zero with ha|hb
  · rw [ha,mul_zero] at eq
    rw [ha,max_eq_right (Nat.zero_le _)]
    omega
  rw [hb,mul_zero] at eq
  rw [hb,max_eq_left (Nat.zero_le _)]
  omega

theorem rdk_major (base : 7≤A) (de : D=2^A)
    (jl : x≤16*D^3) (wl : y≤16*D^3) (extra : z≤16*D^6) :
    x^2+y^2+z<2^(8*A) ∧ 2*x*y+z<2^(8*A) := by
  have hp : 0<D := by rw [de];positivity
  have bound : 2*(16*D^3)^2+16*D^6<2^(8*A) := by
    calc
      _ = 528*D^6 := by ring
      _ < 2^10*D^6 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2^(10+A*6) := by rw [de,←pow_mul,←pow_add]
      _ ≤ 2^(8*A) := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · apply lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
      (Nat.pow_le_pow_left jl 2) (Nat.pow_le_pow_left wl 2)) extra)
    rw [←two_mul]
    exact bound
  apply lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 jl) wl) extra)
  rw [mul_assoc,←pow_two]
  exact bound

theorem rdk_size (base : 7≤A) (ka : K≤A) (win : u+2*g≤2*K+1)
    (og : g%2=1) (ou : u%2=1) (ct : C≤2^u)
    (tt : T=2^(g/2)) (vv : V=2^((u+3)/2)) (el : E≤V*T) (fl : F≤V*T)
    (pl : P≤1) (nl : N≤1) (mag : max a b<2^(K+1)) :
    let J := 4*C*T^3*P+2*E+g*b
    let W := 4*C*T^3*N+4*C+2*F+g*a
    elmDistance (J^2+W^2+4*T^5*V^2*N) (2*J*W+4*T^5*V^2*P) < 2^(8*A) := by
  intro J W
  let D := 2^A
  have dp : 0<D := by unfold D;positivity
  have tp : 0<T := by rw [tt];positivity
  have md : 2^K≤D := Nat.pow_le_pow_right (by decide) ka
  obtain ⟨_,sq,vt,ts,_⟩ := rdk_scale win og ou tt vv
  have td : T≤D := (Nat.le_self_pow (by decide : 2≠0) T).trans (ts.trans md)
  have cd : C*T^2≤D^2 := by
    rw [mul_comm]
    apply (Nat.mul_le_mul_left _ ct).trans
    apply le_trans _ (Nat.pow_le_pow_left md 2)
    omega
  have d2 : D^2≤D^3 := Nat.pow_le_pow_right dp (by decide)
  have d3 : D≤D^3 := Nat.le_self_pow (by decide) _
  have c3 : C≤D^3 := (Nat.le_mul_of_pos_right _ (by positivity : 0<T^2)).trans (cd.trans d2)
  have tv : V*T≤2*D := vt.trans (Nat.mul_le_mul_left 2 md)
  have cubic (i : ℕ) (lo : i≤1) : 4*C*T^3*i≤4*D^3 := by
    rw [show 4*C*T^3*i=4*((C*T^2)*T)*i by ring]
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.mul_le_mul cd td)) lo).trans
    exact le_of_eq (by ring)
  have index (m : ℕ) (hi : m<2^(K+1)) : g*m≤2*D^3 := by
    have gd : g≤D := (show g≤K by omega).trans (Nat.lt_two_pow_self.le.trans md)
    have gl : m≤2*D := by rw [pow_succ] at hi;omega
    apply (Nat.mul_le_mul gd gl).trans
    rw [show D*(2*D)=2*D^2 by ring]
    exact Nat.mul_le_mul_left _ d2
  have extra (i : ℕ) (lo : i≤1) : 4*T^5*V^2*i≤16*D^6 := by
    rw [show 4*T^5*V^2*i=4*T^3*(V*T)^2*i by ring]
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left td 3))
      (Nat.pow_le_pow_left tv 2)) lo).trans
    rw [show 4*D^3*(2*D)^2*1=16*D^5 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right dp (by decide))
  have jl : J≤16*D^3 := by
    have := cubic P pl
    have := index b ((le_max_right _ _).trans_lt mag)
    unfold J
    omega
  have wl : W≤16*D^3 := by
    have := cubic N nl
    have := index a ((le_max_left _ _).trans_lt mag)
    unfold W
    omega
  have left := (rdk_major base rfl jl wl (extra N nl)).1
  have right := (rdk_major base rfl jl wl (extra P pl)).2
  unfold elmDistance
  omega

#print axioms rdk_quotient
#print axioms rdk_scale
#print axioms rdk_magnitude
#print axioms rdk_major
#print axioms rdk_size

end FiveSeedForest
