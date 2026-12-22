import MallowData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nicotiana_leading (lo : 8*2^i≤x) (hi : x<16*2^i)
    (mem : x/2^i%240∈oxalList) : 15*2^i≤x := by
  have hp : 0<2^i := by positivity
  have h8 := (Nat.le_div_iff_mul_le hp).mpr lo
  have h16 := (Nat.div_lt_iff_lt_mul hp).mpr hi
  rw [Nat.mod_eq_of_lt (by omega : x/2^i<240)] at mem
  have eq := lilac_top _ mem h8 (by omega)
  exact (Nat.le_div_iff_mul_le hp).mp eq.ge

theorem nicotiana_head (H : Mallow x z T n) :
    ∃ k, 4≤k ∧ k<n ∧ x<2^k ∧ 15*2^k≤16*x := by
  have xm := H.xm
  have xp := H.xp
  have ox := H.ox
  have xh := H.xh
  obtain ⟨k,kp,lo,hi⟩ := mallow_length (by omega : 1<x) ox
  have bound : 2^3<2^k := by omega
  have size := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp bound
  have val : 2^k=2^(k-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel kp]
  have below : 2^k<2^n := by omega
  have kn := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp below
  have cut := H.hx.crop (k-4) (by omega)
  have top : 8*2^(k-4)=2^(k-1) := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(k-4)=k-1 by omega]
  have base : 16*2^(k-4)=2^k := by
    rw [show (16:ℕ)=2^4 by decide,←pow_add,Nat.add_sub_of_le size]
  have lead := nicotiana_leading (by omega : 8*2^(k-4)≤x) (by omega) cut
  exact ⟨k,size,kn,hi,by omega⟩

theorem nicotiana_no_two (h : Lilac T n) (le : i+4≤n)
    (lo : 2*2^i≤T) (hi : T<3*2^i) : False := by
  have hp : 0<2^i := by positivity
  have h2 := (Nat.le_div_iff_mul_le hp).mpr lo
  have h3 := (Nat.div_lt_iff_lt_mul hp).mpr hi
  have bad := lilac_forbid _ (h.crop i le)
  rw [show T/2^i=2 by omega] at bad
  exact bad rfl

#print axioms nicotiana_leading
#print axioms nicotiana_head
#print axioms nicotiana_no_two

end FiveSeedForest
