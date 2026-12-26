import BetulaZero

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem btl_tests (H : BtlRun e d u g m t f x q a) (pp : p.Prime) (oddp : p≠2) (sp : p≤127)
    (cycle : 2^N ≡ 1 [MOD p]) (lh : l=bayHeight d%N) (ba : b=a%N) :
    weiTests p l b=true := by
  have lg := H.main.large
  have rm := H.room
  have sz := H.size
  have ap := H.lb
  have tp := H.tp
  have hc := H.main.main.hc
  have small := ulmus_small H.bad (by omega : 8*p≤e)
  rw [weiTests,List.all_eq_true]
  intro j hj
  rw [List.mem_range] at hj
  let i := j+1
  have ip : i≤27 := by unfold i;omega
  have top := (btl_top H (by omega : i≤32)).1
  rw [btl_ones H (by decide : 28≤32) (btl_survive H).1 (by omega : i≤28)] at top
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

theorem btl_phase (H : BtlRun e d u g m t f x q a) :
    bayHeight d%1260=1 ∧ 1260∣a ∧ 3790≤Nat.log 2 e := by
  obtain ⟨_,eq,tr,phase,_⟩ := btl_survive H
  have dv : 60∣a := by omega
  have ap := H.lb
  have tp := H.tp
  have sz := H.size
  have rm := H.room
  let X : Fin 3 := ⟨bayHeight d%18/6,by omega⟩
  let Y : Fin 3 := ⟨a%18/6,by omega⟩
  have s := wei_small X Y (btl_tests H (by decide) (by decide) (by decide)
    (by decide : 2^18 ≡ 1 [MOD 19]) (by dsimp [X];omega) (by dsimp [Y];omega))
  dsimp only [X,Y] at s
  let U : Fin 7 := ⟨bayHeight d%28/4,by omega⟩
  let V : Fin 7 := ⟨a%28/4,by omega⟩
  have l := wei_large U V (btl_tests H (by decide) (by decide) (by decide)
    (by decide : 2^28 ≡ 1 [MOD 29]) (by dsimp [U];omega) (by dsimp [V];omega))
    (btl_tests H (by decide) (by decide) (by decide)
    (by decide : 2^28 ≡ 1 [MOD 127]) (by dsimp [U];omega) (by dsimp [V];omega))
  dsimp only [U,V] at l
  have lim := (dor_scale H.bad H.main (by omega) (by omega) H.before).2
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

theorem btl_exact (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)) :
    t%1260=1259 ∧ bayHeight d%1260=1 ∧ (e%60=7 ∨ e%60=31 ∨ e%60=43) ∧
    3790≤Nat.log 2 e ∧ jsnTop d (bayWidth d) (bayHeight d) (t+1)=2^(t+1) ∧
      jsnTop d (bayWidth d) (bayHeight d) (t+2)=2^(t+2)+1 := by
  obtain ⟨a,R⟩ := btl_run bad H tp head
  obtain ⟨_,eq,_,_,er⟩ := btl_survive R
  obtain ⟨ht,dv,lim⟩ := btl_phase R
  subst a
  exact ⟨by omega,ht,er,lim,R.before,R.after⟩

#print axioms btl_tests
#print axioms btl_phase
#print axioms btl_exact

end FiveSeedForest
