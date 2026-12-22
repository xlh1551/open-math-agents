import NettleUnique

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure NettleUpper (e d f a c h q : ℕ) : Prop where
  df : d*f=2^e+1
  split : e=a+c
  lt : a<c
  big : 1<d
  other : 1<f
  high : 3≤h
  hc : h≤c
  low : 2^(c-h)≤2^c-d
  cap : 2^c-d<2^(c-h+2)
  near : 2^c<2*d
  below : d<2^c
  ex : d+2^(c-a)*f=2*2^c+q
  first : (2^c-d)^2+2^(c-a)=d*q
  second : 2^(c-a)*elmDistance f (2^a)^2+1=f*q
  odd : d%2=1
  oq : q%2=1
  small : q≤d
  main : d^2+2^(c-a) ≡ d*q [MOD 2^c]
  limit : q*2^(2*h)<2^(c+6)

theorem nettle_limit (hc : h≤c) (cap : D<2^(c-h+2)) (bound : 2^c*q≤4*D^2) :
    q*2^(2*h)<2^(c+6) := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^c))
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_right _ bound).trans_lt
  apply (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left cap (by decide : (2:ℕ)≠0))
      (by decide : 0<4)) (show 0<2^(2*h) by positivity)).trans_eq
  rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add,←pow_add,←pow_add]
  congr 1
  omega

theorem nettle_upper (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (ht : F.cost m=h) (wd : F.width=c) (val : F.value=d)
    (df : d*f=2^e+1) (other : 1<f) (split : e=a+c) (lt : a<c) :
    ∃q,NettleUpper e d f a c h q := by
  obtain ⟨high,hc,low,cap,near⟩ := nettle_interval F mm least ht wd val
  have big : 1<d := val ▸ nettle_value_large F mm least
  have pos : 0<2^(c-h) := by positivity
  have below : d<2^c := by omega
  obtain ⟨q,ex,one,two⟩ := yew_identity df split lt
  have main := nettle_quadratic one (le_refl c)
  have oq := Nat.odd_iff.mp (acacia_odd two (by omega))
  have odd : d%2=1 := by
    have := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : c-a≠0)) f
    omega
  have up := acacia_upper lt other near (by unfold elmDistance;omega) ex one two
  have off := acacia_offset other lt ex two
  rw [show elmDistance d (2^c)=2^c-d by unfold elmDistance;omega] at one up off
  have small : q≤d := by
    let D := 2^c-d
    have t := Nat.mul_le_mul_right q (show D+1≤d by unfold D;omega)
    have : q≤D+1 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<D by unfold D;omega)
      unfold D at t ⊢
      nlinarith only [t,off,one]
    unfold D at this
    omega
  exact ⟨q,df,split,lt,big,other,high,hc,low,cap,near,below,ex,one,two,odd,oq,small,
    main,nettle_limit hc cap up⟩

#print axioms nettle_limit
#print axioms nettle_upper

end FiveSeedForest
