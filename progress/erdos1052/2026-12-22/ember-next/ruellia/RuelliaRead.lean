import RuelliaWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem rll_locate (ap : 0<A)
    (balance : M*X^2=A*W) (id : A*q=M*D^2+T)
    (err : R^2*T<A) (lo : L^2*W<R^2*q) (hi : R^2*q<B^2*W) :
    L*X<R*D ∧ R*D<B*X := by
  have scale (k : ℕ) : M*(k*X)^2=A*(k^2*W) := by
    rw [mul_pow,mul_left_comm,balance];ring
  have val : M*(R*D)^2+R^2*T=A*(R^2*q) := by
    rw [mul_left_comm A,id];ring
  have left := Nat.mul_le_mul_left A (show L^2*W+1≤R^2*q from lo)
  rw [mul_add,mul_one,←scale,←val] at left
  have right := Nat.mul_lt_mul_of_pos_left hi ap
  rw [←scale,←val] at right
  constructor
  · exact (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
      (Nat.lt_of_mul_lt_mul_left (show M*(L*X)^2<M*(R*D)^2 by omega))
  exact (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    (Nat.lt_of_mul_lt_mul_left (show M*(R*D)^2<M*(B*X)^2 by omega))

theorem rll_read (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (time : s≤m+3)
    (lo : L^2<(2^s)^2*2^(m+2)*q) (hi : (2^s)^2*2^(m+2)*q<B^2) :
    L≤jsnTop d (bayWidth d) (bayHeight d) (m+s) ∧
    jsnTop d (bayWidth d) (bayHeight d) (m+s)<B ∧ m+s≤bayWidth d-bayHeight d := by
  have sc := H.scale
  have grade := H.grade
  have lt := H.main.lt
  have sp := H.main.split
  have ux := H.ux
  have un : u=elmDistance e (2*bayWidth d) := by unfold elmDistance;omega
  obtain ⟨mp,room,width,len⟩ := waterlily_room bad (m:=m) (by omega)
  have side : KalmiaSide e d (bayWidth d) (bayHeight d) u q (2^u) :=
    Or.inr ⟨rfl,f,x,H.ux,H.main⟩
  obtain ⟨_,_,hj,_,_,M,_,ax,id⟩ := lantana_balance side (k:=m-2) (by omega)
  have small : 2^u≤2^(bayWidth d-bayHeight d) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have qp := H.main.oq
  have top := (lantana_bound H.band).2
  rw [show m-2+2=m by omega] at top
  have even : 2∣(2:ℕ)^m := dvd_pow_self 2 (by omega)
  have err := waterlily_error small H.band.high (by omega : q<2^m) room hj (by omega : m+s≤2*m+3)
  have mult : (2^s)^2*2^(m+2)*q*2^(m-2)=(2^(m+s))^2*q := by
    rw [mul_right_comm _ q,mul_assoc ((2^s)^2) (2^(m+2)),←pow_add,←pow_mul,←pow_add,←pow_mul,
      show s*2+(m+2+(m-2))=(m+s)*2 by omega]
  have left := Nat.mul_lt_mul_of_pos_right lo (by positivity : 0<(2:ℕ)^(m-2))
  have right := Nat.mul_lt_mul_of_pos_right hi (by positivity : 0<(2:ℕ)^(m-2))
  rw [mult] at left right
  obtain ⟨lft,rgt⟩ := rll_locate (by positivity) ax id err left right
  have fit : m+s≤bayWidth d-bayHeight d := by omega
  let P := 2^(bayWidth d-bayHeight d-(m+s))
  have scale : 2^(bayWidth d-bayHeight d)=2^(m+s)*P := by
    unfold P
    rw [←pow_add,Nat.add_sub_of_le fit]
  rw [scale,mul_left_comm L] at lft
  rw [scale,mul_left_comm B] at rgt
  have pos : 0<P := by unfold P;positivity
  exact ⟨(Nat.le_div_iff_mul_le pos).mpr (Nat.lt_of_mul_lt_mul_left lft).le,
    (Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_mul_lt_mul_left rgt),fit⟩

#print axioms rll_locate
#print axioms rll_read

end FiveSeedForest
