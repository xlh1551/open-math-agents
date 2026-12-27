import ZygophyllumRadius
import ZygophyllumDescent
import ZygophyllumGrowth
import ZygophyllumEven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zph_forced (op : Odd p) (orr : Odd r) (om : Odd m) (ml : 3≤m)
    (hh : H=2^((u+1)/2)) (cp : 0 < C) (zp : 1≤Z) (mag : max a b≤Z*H)
    (eq8 : q ≡ 1+2^u [MOD 8]) (eq : 2*q+2*H+p*b=2*(1+2^u)+C+p*a)
    (div : r∣(zphY m (4*m*C:ℕ) (4*m*H:ℕ) (zphL m C H a b)).natAbs)
    (test : ZphRadius m r Z C u c) : False := by
  obtain ⟨hc,hit⟩ := test
  rw [←hh] at hit
  have extra : (2^c)^m∣(zphY m (4*m*C:ℕ) (4*m*H:ℕ) (zphL m C H a b)).natAbs := by
    rcases hc with rfl|⟨rfl,high,kind⟩
    · simp
    obtain ⟨dj,dw,dl⟩ := zph_high op om high hh eq8 eq kind
    exact zph_div dj dw dl m
  have cop := ((Nat.coprime_two_right.mpr orr).pow_right c).pow_right m
  have mp : 0 < m := by omega
  have nz := zph_nonzero (W:=((4*m*H:ℕ):ℤ)) (L:=zphL m C H a b) ml
    (show ((4*m*C:ℕ):ℤ)≠0 by positivity)
  have lo := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (cop.mul_dvd_of_dvd_of_dvd div extra)
  obtain ⟨jb,wb,lb⟩ := zph_coeff ml zp (le_max_left C H) (le_max_right C H) mag
  exact hit.not_ge (lo.trans (zph_growth m (by simpa only [Int.natAbs_natCast] using jb)
    (by simpa only [Int.natAbs_natCast] using wb) lb))

theorem zph_no_bad (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (rp : r.Prime) (fac : e=p*r)
    (ml : 3≤m) (om : Odd m) (gap : r+1=m*(p-1)) (mz : m≤8*Z^2)
    (test : ZphRadius m r Z (zphC e (bayWidth d) u) u c) : False := by
  let H := 2^((u+1)/2)
  have hh : H=2^((u+1)/2) := rfl
  obtain ⟨op,orr,ou,alt,q,small,eq8,md⟩ := zph_witness bad dist rfl hh fac
  obtain ⟨a,b,zero,eq,div⟩ := zph_record pp rp op orr om ml fac gap alt md
  have zp : 1≤Z := by
    by_contra! no
    rw [show Z=0 by omega] at mz
    norm_num at mz
    omega
  have cp : 0 < zphC e (bayWidth d) u := by unfold zphC;split <;> positivity
  have rm : r≤m*p := by have := zph_shift op gap;omega
  have hp := zph_room ml zp rm hh test
  have mag := zph_magnitude pp.pos zp mz rm ou hh hp alt small zero eq
  exact zph_forced op orr om ml hh cp zp mag eq8 eq div test

theorem zph_point {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r)
    (ml : 3≤m) (om : Odd m) (gap : r+1=m*(p-1)) (mz : m≤8*Z^2) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    ZphRadius m r Z (zphC e j u) u c → 4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u test
  by_contra! miss
  exact zph_no_bad ⟨n,S,H,free,rfl,miss⟩ rfl pp rp fac ml om gap mz test

#print axioms zph_forced
#print axioms zph_no_bad
#print axioms zph_point

end FiveSeedForest
