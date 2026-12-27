import AcrocliniumWitness
import AcrocliniumRoom
import AcrocliniumMagnitude
import AcrocliniumCoeff
import AcrocliniumEven
import AcrocliniumEliminate
import AcrocliniumNonzero

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_bound (op : Odd p) (orr : Odd r) (hh : H=2^((u+1)/2))
    (eq8 : q ≡ 1+2^u [MOD 8]) (eq : q+2*H*D+2*p*b=1+2^u+2*C*D^2+2*p*a)
    (hc : AcrScale m t C u c) :
    let Y := sldForm m D (m*C:ℕ) (m*H:ℕ) (acrL m t D C H a b)
    r∣Y.natAbs → Y≠0 → r*(2^c)^m≤Y.natAbs := by
  intro Y div nz
  have cop := ((Nat.coprime_two_right.mpr orr).pow_right c).pow_right m
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr nz)
  apply cop.mul_dvd_of_dvd_of_dvd div
  unfold Y
  rcases hc with rfl|⟨rfl,v,pv,high,cc⟩
  · simp
  obtain ⟨dj,dw,dl⟩ := acr_high op hh eq8 eq pv high cc
  exact acr_div dj dw dl m D

theorem acr_no_bad (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (rp : r.Prime) (fac : e=p*r) (ml : 3≤m) (om : Odd m)
    (gap : r=m*(p-1)+t) (tt : t=2*k+1) (mz : m+1≤8*Z^2)
    (test : AcrTest m t k r Z (zphC e (bayWidth d) u) u c) : False := by
  let D := 2^k
  let H := 2^((u+1)/2)
  have dd : D=2^k := rfl
  have hh : H=2^((u+1)/2) := rfl
  have dp : 1≤D := by rw [dd];exact Nat.one_le_pow _ _ (by decide)
  have zp : 1≤Z := by
    by_contra! no
    rw [show Z=0 by omega] at mz
    norm_num at mz
  have ot : Odd t := ⟨k,tt⟩
  obtain ⟨op,orr,ou,alt,q,large,small,eq8,md⟩ := acr_witness bad dist rfl hh fac
  obtain ⟨mr,hp,rm⟩ := acr_room ml gap tt dd hh test
  obtain ⟨a,b,zero,eq,div⟩ := acr_record pp rp op orr om ml mr fac gap tt dd alt eq8 md
  have mag := acr_mag pp.pos zp mz rm dp ou hh hp alt small zero eq
  have altmag := acr_mag (Z:=m) pp.pos (by omega) (by nlinarith) rm dp ou hh hp alt small zero eq
  have nz := acr_nonzero op om ml tt dd ou hh alt large eq8 eq altmag
  obtain ⟨scale,hit⟩ := test
  have lo := acr_bound op orr hh eq8 eq scale div nz
  obtain ⟨jb,wb,lb⟩ := acr_coeff (C:=zphC e (bayWidth d) u) dp zp om ot mag
  exact hit.not_ge (lo.trans (acr_growth m D (by simpa only [acrR,Int.natAbs_natCast] using jb)
    (by simpa only [acrR,Int.natAbs_natCast] using wb) lb))

theorem acr_point {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r)
    (ml : 3≤m) (om : Odd m) (gap : r=m*(p-1)+t) (tt : t=2*k+1) (mz : m+1≤8*Z^2) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    AcrTest m t k r Z (zphC e j u) u c → 4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u test
  by_contra! miss
  exact acr_no_bad ⟨n,S,H,free,rfl,miss⟩ rfl pp rp fac ml om gap tt mz test

#print axioms acr_bound
#print axioms acr_no_bad
#print axioms acr_point

end FiveSeedForest
