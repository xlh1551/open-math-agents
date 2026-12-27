import TracheliumFinish
import TracheliumZero

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll tclZeros tclAll

theorem tcl_mem (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (lo : 3≤m) (gap : r=m*p+g) (gp : 0<g)
    (start : 8≤R) (ra : 2*R≤A) (ka : K≤A) (nb : A+K≤4*R)
    (width : U≤2*R) (uk : U≤2*K)
    (large : 2^A≤p) (le : elmDistance e (2*bayWidth d)≤U)
    (win : elmDistance e (2*bayWidth d)+(m+g-1)≤A+K ∨
      (2*bayWidth d≤e ∧ m+g-1≤A+K)) :
    e%2^R∈tclZeros R U (A+K) ∨ e∈tclAll A K U := by
  have zm : m≤m := le_rfl
  have mz : m+1≤64*m^2 := by nlinarith
  have base : 7≤A := by omega
  have ub := le.trans uk
  have mn : m≤A+K := by omega
  have saved := bad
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
  have span : T^2=2^h ∧ 4≤T ∧ 2∣T ∧ g≤T := by
    by_cases em : Even m
    · exact tgt_span orr em (by have := Nat.even_iff.mp em;omega) gap gp hs tt
    exact sld_span op orr (Nat.odd_iff.mpr (by rw [Nat.even_iff] at em;omega)) lo gap gp hs tt
  obtain ⟨sq,tp,even,gt⟩ := span
  have ct : C*T^2≤2^(A+K) := by rw [sq];exact prt_ct side win
  obtain ⟨de,_,eight⟩ := jade_small_mod dv dp.pos
  have partner := qsn_partner side odd de
  rw [vv] at partner
  have one := partner.of_dvd (show p∣e by rw [show e=p*r from fac];exact dvd_mul_right _ _)
  have two := partner.of_dvd (show r∣e by rw [show e=p*r from fac];exact dvd_mul_left _ _)
  have eq8 := kalmia_eight side odd (by omega) eight
  obtain ⟨v,c,hv,hc,geq,ceq,slack⟩ := tcl_slack hs alt sq ct
  change u≤U at le
  have hp := hd.trans ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ka).trans large)
  have gp' := gd.trans large
  by_cases em : Even m
  · have ml : 4≤m := by have := Nat.even_iff.mp em;omega
    obtain ⟨E,F,sg,left⟩ := tgt_left pp op orr em fac gap hs tt one
    obtain ⟨y,hy,right⟩ := tgt_right rp orr em odd fac gap hs tt
    obtain ⟨a,b,zero,eq⟩ := qsn_crt op even four eq8 sg left
    obtain ⟨x,hx,bit⟩ := tgt_sign_bit (tgtK m) sg
    obtain ⟨mag,cap⟩ := tgt_magnitude ka large zm mz gap gb ub ou ct tp td hh small zero sg eq
    by_cases pos : 0<tgtDelta m g C H T a b x y
    · have sz := tgt_size x y em base ka lo md gd zm ct tp td hd mag
      have dvdY := tgt_eliminate (j:=y) rp ml mr em gap alt two (by push_cast;exact right) eq bit
      apply Or.inr
      apply tcl_finish (e:=e) fac rp lo large mz mn gap gp' le ou hh tt hp
        (td.trans large) small hv hc geq ceq slack hx hy zero sg eq
      rw [tthDelta,if_pos (Nat.even_iff.mp em)]
      exact ⟨pos,sz,dvdY⟩
    exact Or.inl (tcl_zero saved side start ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ra).trans large)
      le (le.trans width) mn nb fac orr gap ml em gp tt tp gt hh ou hp gp' small cap eq bit pos)
  have par : m%2≠0 := fun h => em (Nat.even_iff.mpr h)
  have om : Odd m := Nat.odd_iff.mpr (by omega)
  have left := sld_left pp op orr om fac gap hs tt
  have right := sld_right rp op orr om odd fac gap hs tt
  obtain ⟨a,b,zero,eq⟩ := sld_signed op even four eq8 left one
  obtain ⟨mag,cap⟩ := sld_magnitude ka large zm mz gap gb ub ou ct tp td hh small zero eq
  have pos := sld_positive (b:=b) om tp even gt hl alt cap
  have sz := sld_size base ka lo md gd zm ct tp td hd mag
  have dvdY := sld_eliminate rp lo mr gap alt two right eq
  apply Or.inr
  apply tcl_finish (e:=e) (E:=2*H*T) (F:=0) (x:=0) (y:=0) fac rp lo large mz mn gap gp' le ou hh tt hp
    (td.trans large) small hv hc geq ceq slack (by decide) (by decide) zero
    (Or.inl ⟨rfl,rfl⟩) (by rw [add_zero];exact eq)
  rw [tthDelta,if_neg par]
  exact ⟨pos,sz,dvdY⟩

#print axioms tcl_mem

end FiveSeedForest
