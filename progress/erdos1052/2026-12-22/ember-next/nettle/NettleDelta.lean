import NettlePair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nettle_delta (H : NettleUpper e d f a c h q) :
    ∃δ : ℕ, f=2^a+δ ∧ 0<δ ∧ δ*2^h<2^(a+3) ∧ h<a+3 := by
  have df := H.df
  rw [H.split,pow_add] at df
  have gt : 2^a<f := by
    by_contra! le
    have := Nat.mul_le_mul H.below.le le
    rw [mul_comm (2^c)] at this
    omega
  obtain ⟨δ,eq⟩ := Nat.exists_eq_add_of_le gt.le
  have pos : 0<δ := by omega
  have rel : d*δ=2^a*(2^c-d)+1 := by
    rw [Nat.mul_sub]
    rw [eq,mul_add,mul_comm d (2^a)] at df
    have := Nat.mul_le_mul_left (2^a) H.below.le
    omega
  have bd : d*δ≤2^a*2^(c-h+2) := by
    have cap := Nat.mul_le_mul_left (2^a) (show 2^c-d+1≤2^(c-h+2) from H.cap)
    rw [mul_add,mul_one] at cap
    have : 0<2^a := by positivity
    omega
  have small : δ*2^h<2^(a+3) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^c))
    calc
      2^c*(δ*2^h) < (2*d)*(δ*2^h) := Nat.mul_lt_mul_of_pos_right H.near (by positivity)
      _ = 2*(d*δ)*2^h := by ring
      _ ≤ 2*(2^a*2^(c-h+2))*2^h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bd)
      _ = 2^c*2^(a+3) := by
        rw [←pow_add,←pow_succ',←pow_add,←pow_add]
        congr 1
        have := H.hc
        omega
  refine ⟨δ,eq,pos,small,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ?_⟩
  exact (Nat.le_mul_of_pos_left _ pos).trans_lt small

theorem nettle_fourth (H : NettleUpper e d f a c h q)
    (eq : f=2^a+x) (t1 : t≤e) (t2 : t≤4*a) :
    f∣2^(e-t)*x^4+2^(4*a-t) := by
  have odd : Odd f := by
    have dv := dvd_pow_self 2 (show e≠0 by have := H.lt;have := H.split;omega)
    have od : Odd (d*f) := Nat.odd_iff.mpr (by rw [H.df];omega)
    exact (Nat.odd_mul.mp od).2
  have z : f ≡ 0 [MOD f] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl f)
  have sq : x^2 ≡ (2^a)^2 [MOD f] := by
    have ident : x^2+2*2^a*f=(2^a)^2+f*f := by rw [eq];ring
    have rel := (Nat.ModEq.refl (a:=x^2)).add (z.mul_left (2*2^a))
    rw [ident] at rel
    simpa using rel.symm.trans ((Nat.ModEq.refl (a:=(2^a)^2)).add (z.mul_left f))
  have four : x^4 ≡ 2^(4*a) [MOD f] := by
    rw [show 4*a=a*(2*2) by omega, pow_mul,show (4:ℕ)=2*2 by decide,pow_mul,pow_mul]
    exact sq.pow 2
  apply ((Nat.coprime_two_right.mpr odd).pow_right t).dvd_of_dvd_mul_left
  rw [mul_add,←mul_assoc,←pow_add,←pow_add,Nat.add_sub_of_le t1,Nat.add_sub_of_le t2]
  apply Nat.modEq_zero_iff_dvd.mp
  apply ((four.mul_left (2^e)).add_right (2^(4*a))).trans
  rw [←add_one_mul,←H.df]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

#print axioms nettle_delta
#print axioms nettle_fourth

end FiveSeedForest
