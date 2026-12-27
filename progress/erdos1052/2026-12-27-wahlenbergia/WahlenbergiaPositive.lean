import WahlenbergiaPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem whg_positive (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (fac : e=p*r) (per : WhgPeriod p D L)
    (shift : r=m*L+t) (tt : 7≤t) (ke : 64*K≤e)
    (du : u≤Nat.log 2 p+K) (dt : t≤Nat.log 2 p+K)
    (branch : 2*bayWidth d≤e ∨ u+t≤Nat.log 2 p+K)
    (fail : e+u+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    t%2=1 ∧ 0<K ∧ ∃ q C, KalmiaSide e d (bayWidth d) (bayHeight d) u q C ∧
      ∃ s : ℕ, s<2 ∧ UroSigned K p (uroLeft s t u q) (uroRight s t u C) := by
  obtain ⟨q,C,_,side,_,_,ou,_,small⟩ := vls_grade (K:=K) (t:=0) bad dist pp (by omega)
  rw [pow_zero,one_mul] at small
  have cap : 2^t<2*(p*2^K) := by
    have := vls_power pp dt
    omega
  obtain ⟨N,span,period⟩ := whg_span fac per m
  have er : e=2*N+t := by omega
  obtain ⟨ot,s,hs,md,ne⟩ := whg_positive_sign bad dist side pp fac er period tt ke cap
  obtain ⟨hx,hy⟩ := vls_positive_size side pp ou ot small du dt branch s
  exact ⟨ot,vls_nonzero md ne hx hy,q,C,side,s,hs,
    vls_difference (md.of_dvd (dvd_mul_left p 8)) ne hx hy⟩

theorem whg_data {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (per : WhgPeriod p D L)
    (shift : r=m*L+t) (tt : 7≤t) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    u≤Nat.log 2 p → t≤Nat.log 2 p → (2*j≤e ∨ u+t≤Nat.log 2 p) →
      4*bayHeight d+min (Nat.log 2 e+u) (2*Nat.log 2 p+19)≤e+u+15 := by
  intro e j u du dt branch
  by_contra! miss
  have bad : PoppyBad e d := ⟨n,S,H,free,rfl,by omega⟩
  have pos := (whg_positive (u:=u) (K:=0) bad rfl pp fac per shift tt
    (by omega) du dt branch (by omega)).2.1
  omega

theorem whg_data_five {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (res : p%8=1)
    (shift : r=5*(p/2)+7) (base : 22≤Nat.log 2 p)
    (width : elmDistance (padicValNat 2 n) (2*bayWidth d)≤15) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  have per := whg_half pp res
  have lim := whg_small (b:=2) pp fac per (by omega) shift.le (by decide) (by decide)
  have hit := whg_data H free pp fac per shift (by decide) (by omega) (by omega)
    (Or.inr (by omega))
  omega

#print axioms whg_positive
#print axioms whg_data
#print axioms whg_data_five

end FiveSeedForest
