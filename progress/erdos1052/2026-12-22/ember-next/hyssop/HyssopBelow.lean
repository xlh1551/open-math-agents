import HyssopEquation

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hyssop_two (H : GingerRecord e d j h u g m q k)
    (large : 8≤a) (cp : 1≤c) (small : c≤15) (form : e+c=2^a)
    (range : u=a+r) (lo : 2≤r) (hi : r+3≤a) (cap : g+13≤a)
    (cl : c≤2^L) (mid : m+L≤a+20) : c=1 ∧ k+2=2^r ∧ 2^a<q := by
  obtain ⟨t,et⟩ := Nat.exists_eq_add_of_le (hyssop_k H large small form range lo hi)
  have par := hyssop_even H
  have dv : 4∣2^r := pow_dvd_pow 2 lo
  have gt := Nat.mul_le_mul_left (2^a) (show 2≤t by omega)
  have vl := Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2≤a by omega)
  have vp : 0<2^((u+3)/2) := by positivity
  have bounds : 2^a<q ∧ 2^a*t≤q+2^a := by
    rcases hyssop_equation H form range et.symm with ⟨_,x⟩|⟨_,x⟩ <;> omega
  have mod := hyssop_mod H form range hi et.symm
  have zres : c*t%4=2 := by
    have eq := mod.of_dvd dv
    have := H.oq
    unfold Nat.ModEq at eq
    omega
  have two := hyssop_rows H range cap bounds.1 bounds.2 small cl mid zres mod
  have cmp := Nat.mul_le_mul_left c (show 2≤t by omega)
  have one : c=1 := by omega
  rw [one,one_mul] at two
  exact ⟨one,by omega,bounds.1⟩

theorem hyssop_below (H : GingerRecord e d j h u g m q k)
    (res : e%6=1) (large : 8≤a) (cp : 1≤c) (small : c≤15)
    (form : e+c=2^a) (cl : c≤2^L) : 2*a≤u+1 ∨ 2*a+42≤u+g+2*L := by
  by_contra! bad
  have log := hyssop_log (by omega) cp small form
  have dist := H.dist
  have cap := H.cap
  have sc := H.scale
  have sp := H.witness.lower.split
  obtain ⟨r,range⟩ := Nat.exists_eq_add_of_le (show a≤u by omega)
  obtain ⟨one,eq,high⟩ := hyssop_two H large cp small form range
    (by omega) (by omega) (by omega) cl (by omega)
  subst c
  obtain ⟨ar,mr,er⟩ := hyssop_code H (by omega) form res range eq
  have rel := ((hyssop_equation H form range eq).resolve_right
    (by rintro ⟨he,_⟩;omega)).2
  have vl := Nat.pow_le_pow_right (by decide : 0<2) (show r+2≤(u+3)/2 by omega)
  rw [pow_add] at vl
  have qp : q<2^(a+1) := by rw [pow_succ];omega
  have ma : a<m := by
    by_contra! h
    exact (not_lt.mpr (Nat.pow_le_pow_right (by decide : 0<2) h)) (high.trans H.upper)
  exact (not_lt.mpr (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : a+1≤m-2))) (H.lower.trans qp)

#print axioms hyssop_two
#print axioms hyssop_below

end FiveSeedForest
