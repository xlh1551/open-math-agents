import HyssopResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hyssop_even (H : GingerRecord e d j h u g m q k) : k%4=2 := by
    have ek := H.ek
    have mod : e*k%4=2 := by omega
    rw [Nat.mul_mod] at mod
    have he : e%4=1 ∨ e%4=3 := by
      rcases H.witness.eq with ⟨he,_⟩|⟨he,_⟩ <;> omega
    rcases he with x|x <;> rw [x] at mod <;> omega

theorem hyssop_log (large : 6≤a) (cp : 1≤c) (cl : c≤15) (form : e+c=2^a) :
    Nat.log 2 e+1=a := by
  have big : 64≤2^a := Nat.pow_le_pow_right (by decide : 0<2) large
  have low : 2^(a-1)≤e := by
    have eq : 2^(a-1)*2=2^a := by rw [←pow_succ,show a-1+1=a by omega]
    omega
  have := Nat.le_log_of_pow_le (by decide : 1<2) low
  have := (Nat.log_lt_iff_lt_pow (by decide : 1<2) (by omega : e≠0)).mpr
    (show e<2^a by omega)
  omega

theorem hyssop_k (H : GingerRecord e d j h u g m q k)
    (large : 8≤a) (cl : c≤15) (form : e+c=2^a)
    (range : u=a+r) (lo : 2≤r) (hi : r+3≤a) : k≤2^r := by
  by_contra! bad
  have big : 256≤2^a := Nat.pow_le_pow_right (by decide : 0<2) large
  have ker : 2^u=e*2^r+c*2^r := by rw [←add_mul,form,←pow_add,range]
  have ea : 8*2^r≤2^a := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,add_comm]
    exact Nat.pow_le_pow_right (by decide : 0<2) hi
  have sc := Nat.mul_le_mul_right (2^r) cl
  have vl := Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2≤a by omega)
  have small : 2^u<e*(2^r+2) := by rw [mul_add];omega
  have even := hyssop_even H
  have four : 4∣2^r := pow_dvd_pow 2 lo
  have edge : e+1=4*h := by
    by_contra no
    have low := Nat.mul_le_mul_left e (show 2^r+2≤k by omega)
    have := H.witness.gain no
    omega
  have odd := H.odd
  have he : e%8=3 := by omega
  have ek := H.ek
  rw [Nat.mul_mod,he] at ek
  have hit := (H.witness.eq.resolve_left (by rintro ⟨x,_⟩;omega)).2
  by_cases two : r=2
  · have cmp := Nat.mul_le_mul_left e (show 2^r+2≤k by omega)
    rw [mul_add] at cmp
    rw [two] at ker sc cmp
    omega
  have eight : 8∣2^r := pow_dvd_pow 2 (by omega : 3≤r)
  have cmp := Nat.mul_le_mul_left e (show 2^r+6≤k by omega)
  rw [mul_add] at cmp
  omega

#print axioms hyssop_even
#print axioms hyssop_log
#print axioms hyssop_k

end FiveSeedForest
