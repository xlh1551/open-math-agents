import FernRoom

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_short (up : 0<u) (big : 1<q)
    (eq : 2^u*elmDistance d (2^a)^2+1=d*q) (disc : q^2≤4*2^u) :
    q<2^u := by
  by_contra! no
  have low : 2^u≤4 := by
    by_contra! high
    nlinarith only [disc,no,high]
  have small : u≤2 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp low
  have oq := Nat.odd_iff.mp (acacia_odd eq up)
  interval_cases u
  · rw [show (2:ℕ)^1=2 by decide] at disc
    nlinarith only [disc,show 3≤q by omega]
  rw [show (2:ℕ)^2=4 by decide] at disc no
  nlinarith only [disc,show 5≤q by omega]

theorem fern_hit (size : 128≤M) (lo : 100*M<e) (hi : e≤200*M)
    (legal : EdelPath d) (big : 1<d) (dvd : d∣2^e+1)
    (split : e=2*a+u) (up : 0<u) (other : 1<q)
    (eq : 2^u*elmDistance d (2^a)^2+1=d*q) (disc : q^2≤4*2^u) :
    e∈fernBand M := by
  obtain ⟨lim,small,close⟩ := fern_range size hi split eq up other disc
  obtain ⟨f,df⟩ := dvd
  have prod := (mul_comm f d).trans df.symm
  have sep : e=a+(a+u) := by omega
  have lt : a<a+u := by omega
  have first : 2^(a+u-a)*elmDistance d (2^a)^2+1=d*q := by
    rw [Nat.add_sub_cancel_left];exact eq
  have odd : Odd d := Nat.odd_iff.mpr
    ((rose_parity df.symm (by omega)).resolve_right (by omega)).1
  obtain ⟨w,ex,_,eqw⟩ := yew_identity prod sep lt
  have wq : w=q := Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (eqw.symm.trans first)
  subst w
  have room := fern_room size
  apply magnolia_wide_mem lo hi prod sep lt ex first (by omega)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(u,q%2^(2*Nat.log 2 M+20)),mem_product.mpr ⟨mem_range.mpr lim,
    fern_read legal big odd eq (fern_short up other eq disc) _⟩,fern_lift disc close⟩,small⟩

#print axioms fern_short
#print axioms fern_hit

end FiveSeedForest
