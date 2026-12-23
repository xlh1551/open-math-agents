import VacciniumCarry

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def weiTests (p h a : ℕ) : Bool :=
  (List.range 27).all fun j =>
    !((2^(a+(j+1))+(2^(j+1)-1))%p == 2^(h+(a+(j+1)))%p)

theorem wei_small : ∀ x y : Fin 3,
    weiTests 19 (6*x.val+1) (6*y.val)=true → x.val=0 ∧ y.val=0 := by decide +kernel

theorem wei_large : ∀ x y : Fin 7,
    weiTests 29 (4*x.val+1) (4*y.val)=true →
    weiTests 127 (4*x.val+1) (4*y.val)=true → x.val=0 ∧ y.val=0 := by decide +kernel

theorem wei_reduce (cycle : 2^N ≡ 1 [MOD p]) (hl : l=h%N) :
    2^h ≡ 2^l [MOD p] := by
  have hit := cycle.pow (h/N)
  rw [←pow_mul,one_pow] at hit
  have out := hit.mul_right (2^(h%N))
  rwa [←pow_add,Nat.div_add_mod,one_mul,←hl] at out

theorem wei_tests (H : RdoRun e d u g m t f x q a) (pp : p.Prime) (oddp : p≠2) (sp : p≤127)
    (cycle : 2^N ≡ 1 [MOD p]) (lh : l=bayHeight d%N) (ba : b=a%N) :
    weiTests p l b=true := by
  have lg := H.main.large
  have rm := H.room
  have sz := H.size
  have ap := H.ap
  have dv := (tri_phase H).2.1
  have hc := H.main.main.hc
  have small := ulmus_small H.bad (by omega : 8*p≤e)
  rw [weiTests,List.all_eq_true]
  intro j hj
  rw [List.mem_range] at hj
  let i := j+1
  have ip : i≤27 := by unfold i;omega
  have top := (rdo_top H (by omega : i<a)).1
  rw [tri_ones H (by omega : 27<a) (vac_ones H) ip] at top
  have eq := H.main.band.sum
  generalize hx : 2^bayWidth d-d=D at eq
  rw [show bayWidth d=bayHeight d+(a+i)+(bayWidth d-bayHeight d-(a+i)) by omega,
    pow_add] at eq
  have fl := endive_floor H.main.band.pos eq (by positivity)
  unfold jsnTop at top
  rw [hx] at top
  rw [top] at fl
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
  intro hit
  have md := (wei_reduce cycle ba).mul_right (2^i)
  rw [←pow_add,←pow_add] at md
  have rt := (wei_reduce cycle lh).mul md
  rw [←pow_add,←pow_add] at rt
  have aux := ((md.add_right (2^i-1)).trans
    (show 2^(b+i)+(2^i-1) ≡ 2^(l+(b+i)) [MOD p] from hit)).trans rt.symm
  have fl' : (d-1)/2^(bayWidth d-bayHeight d-(a+i))+1+(2^(a+i)+(2^i-1))=
      2^(bayHeight d+(a+i)) := by omega
  rw [←fl'] at aux
  exact saffron_avoid H.bad pp oddp small _ (Nat.add_modEq_right_iff.mp aux.symm)

theorem wei_phase (H : RdoRun e d u g m t f x q a) :
    bayHeight d%1260=1 ∧ 1260∣a ∧ 2534≤Nat.log 2 e := by
  obtain ⟨phase,dv,_⟩ := tri_phase H
  have ap := H.ap
  have sz := H.size
  have rm := H.room
  let X : Fin 3 := ⟨bayHeight d%18/6,by omega⟩
  let Y : Fin 3 := ⟨a%18/6,by omega⟩
  have s := wei_small X Y (wei_tests H (by decide) (by decide) (by decide)
    (by decide : 2^18 ≡ 1 [MOD 19]) (by dsimp [X];omega) (by dsimp [Y];omega))
  dsimp only [X,Y] at s
  let U : Fin 7 := ⟨bayHeight d%28/4,by omega⟩
  let V : Fin 7 := ⟨a%28/4,by omega⟩
  have l := wei_large U V (wei_tests H (by decide) (by decide) (by decide)
    (by decide : 2^28 ≡ 1 [MOD 29]) (by dsimp [U];omega) (by dsimp [V];omega))
    (wei_tests H (by decide) (by decide) (by decide)
    (by decide : 2^28 ≡ 1 [MOD 127]) (by dsimp [U];omega) (by dsimp [V];omega))
  dsimp only [U,V] at l
  have lim := (qja_scale H.bad H.main H.small ap (by omega) H.before).2
  have a18 : 18∣a := by omega
  have a28 : 28∣a := by omega
  have h18 : 18∣bayHeight d-1 := by omega
  have h28 : 28∣bayHeight d-1 := by omega
  have join : ∀ z : ℕ, 60∣z → 18∣z → 28∣z → 1260∣z := by
    intro z x y w
    exact (show Nat.lcm (Nat.lcm 60 18) 28=1260 by decide) ▸ Nat.lcm_dvd (Nat.lcm_dvd x y) w
  have aa := join a dv a18 a28
  have hh := join (bayHeight d-1) (by omega) h18 h28
  exact ⟨by omega,aa,by omega⟩

open FiveNoFive FiveSuccessorCatalog

theorem wei_limit {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d)
    (small : 2*padicValNat 2 n<4*bayHeight d+2*bayWidth d+14) :
    bayHeight d%1260=1 ∧ 2^2534≤padicValNat 2 n := by
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have ht : t≤9 := by omega
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  obtain ⟨a,run⟩ := rdo_run fail H ht
  obtain ⟨phase,_,lim⟩ := wei_phase run
  exact ⟨phase,(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) lim).trans
    (Nat.pow_log_le_self _ (by have := H.large;omega))⟩

#print axioms wei_small
#print axioms wei_large
#print axioms wei_reduce
#print axioms wei_tests
#print axioms wei_phase
#print axioms wei_limit

end FiveSeedForest
