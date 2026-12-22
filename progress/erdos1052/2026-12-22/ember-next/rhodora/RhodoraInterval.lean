import QuillajaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def rdoU (d a i : ℕ) := jsnTop d (bayWidth d) (bayHeight d) (a+i)-2^(a+i)
def rdoV (q m a i : ℕ) := jsnBottom q m (a+i+1)-2^(a+i-1)

structure RdoRun (e d u g m t f x q a : ℕ) : Prop where
  bad : PoppyBad e d
  main : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q
  small : t≤9
  ap : 16≤a
  dv : 4∣a
  room : 2*a≤m
  size : m≤bayWidth d-bayHeight d
  before : jsnTop d (bayWidth d) (bayHeight d) a=2^a
  after : jsnTop d (bayWidth d) (bayHeight d) (a+1)=2^(a+1)+1

theorem rdo_run (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (small : t≤9) : ∃ a, RdoRun e d u g m t f x q a := by
  obtain ⟨a,ap,room,dv,pre,post⟩ := pac_start bad H small
  exact ⟨a,bad,H,small,ap,dv,(qja_scale bad H small ap room pre).1,
    (nym_data bad H).2.1,pre,post⟩

theorem rdo_round (pmin : 4*T+2*U≤p) (pmax : p≤4*T+2*U+1)
    (sq : (U+1)^2≤4*T) (lo : p^2<16*T*(n+1)) (hi : 16*T*n<(p+1)^2) :
    T+U≤n ∧ n≤T+U+1 := by
  constructor
  · by_contra! no
    nlinarith only [lo,Nat.pow_le_pow_left pmin 2,Nat.zero_le (U^2),
      Nat.mul_le_mul_left (16*T) (show n+1≤T+U by omega)]
  by_contra! no
  have h := Nat.pow_le_pow_left (show p+1≤4*T+2*U+2 by omega) 2
  nlinarith only [hi,h,sq,Nat.mul_le_mul_left (16*T) (show T+U+2≤n by omega)]

theorem rdo_top (H : RdoRun e d u g m t f x q a) (ip : i<a) :
    jsnTop d (bayWidth d) (bayHeight d) (a+i)=2^(a+i)+rdoU d a i ∧ rdoU d a i<2^i := by
  have rm := H.room
  have sz := H.size
  have pre := H.before
  have eq : jsnTop d (bayWidth d) (bayHeight d) (a+i)/2^i=2^a := by
    unfold jsnTop at pre ⊢
    rw [Nat.div_div_eq_div_mul,←pow_add,
      show bayWidth d-bayHeight d-(a+i)+i=bayWidth d-bayHeight d-a by omega, pre]
  obtain ⟨lo,hi⟩ := nerine_floor (jsnTop d (bayWidth d) (bayHeight d) (a+i))
    (by positivity : 0<2^i)
  rw [eq] at lo hi
  rw [add_mul,one_mul] at hi
  unfold rdoU
  rw [pow_add]
  omega

theorem rdo_pair (H : RdoRun e d u g m t f x q a) (ip : i<a) :
    jsnBottom q m (a+i+1)=2^(a+i-1)+rdoV q m a i ∧
    rdoU d a i≤rdoV q m a i ∧ rdoV q m a i≤rdoU d a i+1 := by
  have rm := H.room
  have sz := H.size
  have ap := H.ap
  have km : a+i+1≤m := by omega
  have kj : a+i+1≤bayWidth d-bayHeight d := by omega
  obtain ⟨top,ub⟩ := rdo_top H ip
  obtain ⟨b,bm,step⟩ := jsn_child (y:=2^bayWidth d-d) kj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  change jsnTop d (bayWidth d) (bayHeight d) (a+i+1)=
    2*jsnTop d (bayWidth d) (bayHeight d) (a+i)+b at step
  rw [top,mul_add,←pow_succ'] at step
  obtain ⟨lo,hi⟩ := jsn_band H.main.band (by omega : 2≤a+i+1) kj km (by omega)
    (rfl : jsnTop d (bayWidth d) (bayHeight d) (a+i+1)=_)
    (rfl : jsnBottom q m (a+i+1)=_)
  let T := 2^(a+i-1)
  have two : 2^(a+i+1)=4*T := by
    unfold T
    rw [show 4=(2:ℕ)^2 by decide,←pow_add,show 2+(a+i-1)=a+i+1 by omega]
  have four : 2^(a+i+1+2)=16*T := by rw [pow_add,two];ring
  rw [four] at lo hi
  have sq : (rdoU d a i+1)^2≤4*T := by
    apply (Nat.pow_le_pow_left (show rdoU d a i+1≤2^i by omega) 2).trans
    rw [←two,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hit := rdo_round (p:=jsnTop d (bayWidth d) (bayHeight d) (a+i+1))
    (by omega) (by omega) sq lo hi
  unfold T at hit
  unfold rdoV
  omega

#print axioms rdo_run
#print axioms rdo_round
#print axioms rdo_top
#print axioms rdo_pair

end FiveSeedForest
