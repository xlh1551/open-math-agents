import FennelSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

structure GingerRecord (e d j h u g m q k : ℕ) : Prop where
  witness : XenonWitness e d j h u q k
  grade : g+4*h=e+4
  scale : 2*m=u+g
  upper : q<2^m
  lower : 2^(m-2)<q
  odd : h%2=1
  oq : q%8=1
  ek : e*k%8=2
  dist : Nat.log 2 e+3≤u
  far : 39≤u
  cap : g+12≤Nat.log 2 e

theorem ginger_low (L : PeonyLower e d j h u q) (scale : 2*m+4*h=e+u+4) (deep : 2≤m) :
    2^(m-2)<q := by
  have sp := L.split
  have le := L.ha
  have base := L.below
  have pos := L.big
  have cmp := Nat.mul_le_mul_left (2^u) (Nat.pow_le_pow_left L.low 2)
  rw [←pow_mul,←pow_add,show u+(j-h)*2=j+(m-2) by omega,pow_add] at cmp
  have hit := L.first
  have qp : 0<q := by by_contra! bad;rw [show q=0 by omega,mul_zero] at hit;omega
  have step := Nat.mul_lt_mul_of_pos_right base qp
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^j))
  omega

theorem ginger_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    ∃ m q k, GingerRecord e d j h (e-2*j) (e+4-4*h) m q k := by
  intro e j h
  have no := Nat.not_le.mpr bad
  obtain ⟨side,q,k,W⟩ := (xenon_witness D free ep).resolve_left no
  have far := (yucca_prime D free ep).resolve_left no
  have bd := ((jade_prime D free ep).resolve_left no).2.1
  change 96*e≤17*2^(e-2*j) at bd
  have lo := jade_log (u:=e-2*j) (k:=2) (show 0<e from ep.pos) (by omega)
  obtain ⟨_,_,_,_,low,cap,_⟩ := (gardenia_data D free).resolve_left no
  change 3≤e+4-4*h at low
  change e+4-4*h≤Nat.log 2 e-12 at cap
  obtain ⟨q',C,m,H,eight,_,_,scale,lt⟩ := dill_data D free bad
  have dist : elmDistance e (2*j)=e-2*j := by unfold elmDistance;omega
  change KalmiaSide e d j h (elmDistance e (2*j)) q' C at H
  change 2*m=elmDistance e (2*j)+(e+4-4*h) at scale
  rw [dist] at H scale
  rcases H with ⟨_,L⟩|⟨_,f,x,_,U⟩
  · have same : q'=q := Nat.eq_of_mul_eq_mul_left (by have := L.big;omega : 0<d)
      (L.first.symm.trans W.lower.first)
    subst q'
    have oq := fern_eight eight L.first (by omega)
    have a : 8∣2^(e-2*j) := pow_dvd_pow 2 (by omega : 3≤e-2*j)
    have b : 8∣2^((e-2*j+3)/2) := pow_dvd_pow 2 (by omega : 3≤(e-2*j+3)/2)
    have eq := W.eq
    change XenonEq e (e-2*j) q k at eq
    have ek : e*k%8=2 := by rcases eq with ⟨_,v⟩|⟨_,v⟩ <;> omega
    exact ⟨m,q,k,W,by omega,scale,lt,ginger_low L (by omega) (by omega),
      Nat.odd_iff.mp (camellia_leaf D free).2.2,oq,ek,lo,by omega,by omega⟩
  have := U.split
  have := U.lt
  omega

#print axioms ginger_low
#print axioms ginger_data

end FiveSeedForest
