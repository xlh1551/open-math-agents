import IndigoBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem indigo_width (H : GingerRecord e d j h u g m q k)
    (main : 2^a*t≤q+2^a) (top : q≤2^a*t+2^a)
    (lt : 2^b+1<t) (gt : t+1<2^(b+1)) : a+b<m ∧ m≤a+b+2 := by
  have low := Nat.mul_lt_mul_of_pos_left lt (by positivity : 0<2^a)
  have high := Nat.mul_lt_mul_of_pos_left gt (by positivity : 0<2^a)
  rw [mul_add,mul_one,←pow_add] at low high
  have ql : 2^(a+b)<q := by omega
  have qh : q<2^(a+(b+1)) := by omega
  have l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (ql.trans H.upper)
  have u := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (H.lower.trans qh)
  omega

theorem indigo_short (H : GingerRecord e d j h u g m q k)
    (large : 8≤a) (form : 2^a+15=e) (range : u=a+r)
    (et : k+18=2^r) : q≤2^a*18 := by
  have dv : 8∣2^a := pow_dvd_pow 2 (by omega : 3≤a)
  have rel := ((indigo_eq H form range et).resolve_right (by rintro ⟨he,_⟩;omega)).2
  have ke := hyssop_even H
  have vp : 0<2^((u+3)/2) := by positivity
  omega

theorem indigo_exclude (H : GingerRecord e d j h u g m q k)
    (band : LantanaBand d j (j-h) (2^j-d) (m-2) q)
    (large : 8≤a) (form : 2^a+c=e) (range : u=a+r)
    (et : k+t=2^r) (main : 2^a*t≤q+2^a) (top : q≤2^a*t+2^a)
    (codes : IndigoCases c t ((2*(m-a))%8)) : False := by
  have big : 256≤2^a := Nat.pow_le_pow_right (by decide : 0<2) large
  rcases codes with ⟨rfl,rfl,P⟩|⟨rfl,P⟩|⟨rfl,P⟩|⟨rfl,P⟩
  · have width := indigo_width (b:=4) H main top (by decide) (by decide)
    have val : m-2=a+3 := by omega
    have base : 2^(m-2)=2^a*2^3 := by rw [val,pow_add]
    have := indigo_short H large form range et
    exact indigo_middle band (by rw [base];omega) (by rw [base];omega)
  · have width := indigo_width (b:=5) H main top (by decide) (by decide)
    have val : m-2=a+5 := by omega
    have base : 2^(m-2)=2^a*2^5 := by rw [val,pow_add]
    exact indigo_middle band (by rw [base];omega) (by rw [base];omega)
  · have width := indigo_width (b:=8) H main top (by decide) (by decide)
    have val : m-2=a+7 := by omega
    have base : 2^(m-2)=2^a*2^7 := by rw [val,pow_add]
    exact indigo_middle band (by rw [base];omega) (by rw [base];omega)
  · have width := indigo_width (b:=13) H main top (by decide) (by decide)
    have val : m-2=a+13 := by omega
    have base : 2^(m-2)=2^a*2^13 := by rw [val,pow_add]
    exact indigo_middle band (by rw [base];omega) (by rw [base];omega)

#print axioms indigo_width
#print axioms indigo_short
#print axioms indigo_exclude

end FiveSeedForest
