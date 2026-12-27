import SolidagoPowers
import SolidagoEliminate
import SolidagoPositive
import SolidagoSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y Z a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def sldY (m g u c i l : ℕ) : ℕ :=
  sldDelta m g (if c=0 then 1 else 2^u) (2^((u+1)/2)) (2^((m+g-1)/2))
    (if i=0 then l else 0) (if i=0 then 0 else l)

theorem sld_encode (alt : C=1 ∨ C=2^u) (tt : T=2^((m+g-1)/2)) (hh : H=2^((u+1)/2))
    (zero : a=0 ∨ b=0) :
    ∃ c i : ℕ, c<2 ∧ i<2 ∧
      sldY m g u c i (max a b)=sldDelta m g C H T a b := by
  obtain ⟨c,hc,hC⟩ : ∃ c : ℕ, c<2 ∧ (if c=0 then 1 else 2^u)=C := by
    rcases alt with lo|hi
    · exact ⟨0,by decide,lo.symm⟩
    exact ⟨1,by decide,hi.symm⟩
  obtain ⟨i,hi,ha,hb⟩ := qsn_bit (v:=max a b) (x:=a) (y:=b) (by omega)
  refine ⟨c,i,hc,hi,?_⟩
  simp only [sldY,←tt,←hh,hC,ha,hb]

theorem sld_span (op : Odd p) (orr : Odd r) (om : Odd m) (ml : 3≤m)
    (gap : r=m*p+g) (gp : 0<g) (hs : h+1=m+g) (tt : T=2^(h/2)) :
    T^2=2^h ∧ 4≤T ∧ 2∣T ∧ g≤T := by
  have mp := Nat.odd_iff.mp (om.mul op)
  have mo := Nat.odd_iff.mp om
  have ro := Nat.odd_iff.mp orr
  have even : h%2=0 := by omega
  have sq : T^2=2^h := by rw [tt,←pow_mul,show h/2*2=h by omega]
  have le : h≤T := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    rw [sq]
    exact oncPrior_myrtle_g even
  exact ⟨sq,by omega,by rw [tt];exact pow_dvd_pow 2 (show 1≤h/2 by omega),by omega⟩

theorem sld_witness (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (ml : 3≤m) (om : Odd m) (gap : r=m*p+g) (gp : 0<g)
    (zm : Z≤m) (mz : m+1≤64*Z^2) (base : 7≤A) (ka : K≤A) (large : 2^A≤p)
    (ub : elmDistance e (2*bayWidth d)≤2*K)
    (win : elmDistance e (2*bayWidth d)+(m+g-1)≤A+K ∨
      (2*bayWidth d≤e ∧ m+g-1≤A+K)) :
    ∃ c i l : ℕ, c<2 ∧ i<2 ∧ l<Z*2^K ∧
      0<sldY m g (elmDistance e (2*bayWidth d)) c i l ∧
      sldY m g (elmDistance e (2*bayWidth d)) c i l<2^(5*m*A) ∧
      r∣sldY m g (elmDistance e (2*bayWidth d)) c i l := by
  have big := (quill_facts bad).2.2.1
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let e := padicValNat 2 n
  let j := bayWidth d
  let u := elmDistance e (2*j)
  let h := m+g-1
  let T := 2^(h/2)
  let H := 2^((u+1)/2)
  have hs : h+1=m+g := by unfold h;omega
  have hb : h≤A+K := by unfold h;omega
  have gb : g≤A+K := by omega
  have md : m≤2^A := by have := qsn_gap ka;omega
  have gd : g≤2^A := gb.trans (qsn_gap ka)
  have mr : m<r := by have := Nat.le_mul_of_pos_right m pp.pos;omega
  have no : ¬4*bayHeight d+Nat.log 2 e≤e+15 := fail.not_ge
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have ou : u%2=1 := by unfold u elmDistance;omega
  obtain ⟨op,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  obtain ⟨dp,_,dv⟩ := (camellia_residue D free).resolve_left no
  obtain ⟨obj,k,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : obj.value∣2^e+1 := by rw [val];exact free.2.1
  obtain ⟨q,C,side⟩ := kalmia_index obj mm least odd dvd
  rw [val,←w,←ht] at side
  change KalmiaSide e d j (bayHeight d) u q C at side
  have small : 16*q^2<2^u*(p*r) := by
    rw [←fac];exact oncPrior_kalmia_small side fail (by omega)
  have alt : C=1 ∨ C=2^u := side.imp And.left And.left
  have tt : T=2^(h/2) := rfl
  have hh : H=2^((u+1)/2) := rfl
  have vv : 2^((u+3)/2)=2*H := by
    rw [hh,←pow_succ',show (u+1)/2+1=(u+3)/2 by omega]
  have four : 4∣2*H := by rw [←vv];exact pow_dvd_pow 2 (show 2≤(u+3)/2 by omega)
  change u≤2*K at ub
  have hd : H≤2^K := by rw [hh];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : H≤2^u := by rw [hh];exact Nat.pow_le_pow_right (by decide) (by omega)
  have td : T≤2^A := by rw [tt];exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨sq,tp,even,gt⟩ := sld_span op orr om ml gap gp hs tt
  have ct : C*T^2≤2^(A+K) := by rw [sq];exact prt_ct side win
  obtain ⟨de,_,eight⟩ := jade_small_mod dv dp.pos
  have partner := qsn_partner side odd de
  rw [vv] at partner
  have one := partner.of_dvd (show p∣e by rw [show e=p*r from fac];exact dvd_mul_right _ _)
  have two := partner.of_dvd (show r∣e by rw [show e=p*r from fac];exact dvd_mul_left _ _)
  have eq8 := kalmia_eight side odd (by omega) eight
  have left := sld_left pp op orr om fac gap hs tt
  have right := sld_right rp op orr om odd fac gap hs tt
  obtain ⟨a,b,zero,eq⟩ := sld_signed op even four eq8 left one
  obtain ⟨mag,cap⟩ := sld_magnitude ka large zm mz gap gb ub ou ct tp td hh small zero eq
  have pos := sld_positive (b:=b) om tp even gt hl alt cap
  have sz := sld_size base ka ml md gd zm ct tp td hd mag
  have dvdY := sld_eliminate rp ml mr gap alt two right eq
  obtain ⟨c,i,hc,hi,code⟩ := sld_encode (m:=m) (g:=g) alt tt hh zero
  refine ⟨c,i,max a b,hc,hi,mag,?_⟩
  change 0<sldY m g u c i (max a b) ∧ sldY m g u c i (max a b)<2^(5*m*A) ∧
    r∣sldY m g u c i (max a b)
  rw [code]
  exact ⟨pos,sz,dvdY⟩

#print axioms sld_encode
#print axioms sld_span
#print axioms sld_witness

end FiveSeedForest
