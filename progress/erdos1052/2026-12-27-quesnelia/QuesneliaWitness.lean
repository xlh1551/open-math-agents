import QuesneliaSigns
import QuesneliaEliminate
import QuesneliaPositive
import QuesneliaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def qsnDelta (g C T V E F P N a b : ℕ) : ℕ :=
  let J := 4*C*T^3+2*T*F+8*g*T*b+4*C*N
  let W := 2*T*E+8*g*T*a+4*C*P
  elmDistance (J^2+W^2+4*T*V^2*N) (2*J*W+4*T*V^2*P)

def qsnY (g u c i t l m : ℕ) : ℕ :=
  let T := 2^((g+1)/2)
  let V := 2^((u+3)/2)
  qsnDelta g (if c=0 then 1 else 2^u) T V
    (if i=0 then V*T else 0) (if i=0 then 0 else V*T)
    (if t=0 then 1 else 0) (if t=0 then 0 else 1)
    (if l=0 then m else 0) (if l=0 then 0 else m)

theorem qsn_bit (h : (x=v ∧ y=0) ∨ (x=0 ∧ y=v)) :
    ∃ i : ℕ, i<2 ∧ (if i=0 then v else 0)=x ∧ (if i=0 then 0 else v)=y := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨0,by decide,a.symm,b.symm⟩
  exact ⟨1,by decide,a.symm,b.symm⟩

theorem qsn_encode (alt : C=1 ∨ C=2^u) (tt : T=2^((g+1)/2)) (vv : V=2^((u+3)/2))
    (side : (E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T))
    (sign : (P=1 ∧ N=0) ∨ (P=0 ∧ N=1)) (zero : a=0 ∨ b=0) :
    ∃ c i t l : ℕ, c<2 ∧ i<2 ∧ t<2 ∧ l<2 ∧
      qsnY g u c i t l (max a b)=qsnDelta g C T V E F P N a b := by
  obtain ⟨c,hc,hC⟩ : ∃ c : ℕ, c<2 ∧ (if c=0 then 1 else 2^u)=C := by
    rcases alt with lo|hi
    · exact ⟨0,by decide,lo.symm⟩
    exact ⟨1,by decide,hi.symm⟩
  obtain ⟨i,hi,hE,hF⟩ := qsn_bit side
  obtain ⟨t,ht,hP,hN⟩ := qsn_bit sign
  obtain ⟨l,hl,ha,hb⟩ := qsn_bit (v:=max a b) (x:=a) (y:=b) (by omega)
  refine ⟨c,i,t,l,hc,hi,ht,hl,?_⟩
  simp only [qsnY,←tt,←vv,hC,hE,hF,hP,hN,ha,hb]

theorem qsn_powers (og : g%2=1) (ou : u%2=1)
    (tt : T=2^((g+1)/2)) (vv : V=2^((u+3)/2)) :
    2≤T ∧ g≤T ∧ 2∣T ∧ 4∣V ∧ V≤2*2^u := by
  have aux (k : ℕ) : 2*k≤2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      by_cases z : k=0
      · subst k;decide
      rw [pow_succ];omega
  rw [tt,vv]
  have := aux ((g+1)/2)
  refine ⟨by omega,by omega,pow_dvd_pow 2 (show 1≤(g+1)/2 by omega),
    pow_dvd_pow 2 (show 2≤(u+3)/2 by omega),?_⟩
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem qsn_witness (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (near : 2*p<r) (base : 7≤A) (ka : K≤A) (large : 2^A≤p)
    (ub : elmDistance e (2*bayWidth d)≤2*K)
    (win : elmDistance e (2*bayWidth d)+(r-2*p)≤A+K ∨
      (2*bayWidth d≤e ∧ r-2*p≤A+K)) :
    ∃ c i t l m : ℕ, c<2 ∧ i<2 ∧ t<2 ∧ l<2 ∧ m<2^(K+1) ∧
      0<qsnY (r-2*p) (elmDistance e (2*bayWidth d)) c i t l m ∧
      qsnY (r-2*p) (elmDistance e (2*bayWidth d)) c i t l m<2^(8*A) ∧
      r∣qsnY (r-2*p) (elmDistance e (2*bayWidth d)) c i t l m := by
  have big := (quill_facts bad).2.2.1
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let e := padicValNat 2 n
  let j := bayWidth d
  let h := bayHeight d
  let u := elmDistance e (2*j)
  let g := r-2*p
  let T := 2^((g+1)/2)
  let V := 2^((u+3)/2)
  have gap : r=2*p+g := by unfold g;omega
  have gb : g≤A+K := by unfold g;omega
  have rt : r≤3*p := by have := qsn_gap ka;omega
  have no : ¬4*h+Nat.log 2 e≤e+15 := fail.not_ge
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have ou : u%2=1 := by unfold u elmDistance;omega
  obtain ⟨op,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  have og : g%2=1 := by have := Nat.odd_iff.mp orr;omega
  obtain ⟨dp,_,dv⟩ := (camellia_residue D free).resolve_left no
  obtain ⟨obj,m,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : obj.value∣2^e+1 := by rw [val];exact free.2.1
  obtain ⟨q,C,H⟩ := kalmia_index obj mm least odd dvd
  rw [val,←w,←ht] at H
  change KalmiaSide e d j h u q C at H
  have ct := prt_ct (g:=g) (a:=A+K) H win
  have small : 16*q^2<2^u*(p*r) := by
    rw [←fac];exact oncPrior_kalmia_small H fail (by omega)
  have alt : C=1 ∨ C=2^u := H.imp And.left And.left
  obtain ⟨de,_,eight⟩ := jade_small_mod dv dp.pos
  have md := qsn_partner H odd de
  have one := md.of_dvd (show p∣e by rw [show e=p*r from fac];exact dvd_mul_right _ _)
  have two := md.of_dvd (show r∣e by rw [show e=p*r from fac];exact dvd_mul_left _ _)
  have eq8 := kalmia_eight H odd (by omega) eight
  have tt : T=2^((g+1)/2) := rfl
  have vv : V=2^((u+3)/2) := rfl
  obtain ⟨tp,gt,even,four,vl⟩ := qsn_powers og ou tt vv
  obtain ⟨E,F,side,left⟩ := qsn_left pp op orr fac gap tt one
  obtain ⟨P,N,sign,right⟩ := qsn_right rp orr odd fac gap tt
  obtain ⟨a,b,zero,eq⟩ := qsn_crt op even four eq8 side left
  have el : E≤V*T := by change (E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T) at side;omega
  have fl : F≤V*T := by change (E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T) at side;omega
  have mag := qsn_magnitude ka large gap gb ub og ct tt vv el fl small zero eq
  have pos := qsn_positive rt (by positivity : 0<2^u) tp (by unfold V;positivity : 0<V)
    gt even four vl alt side sign small zero eq
  have sz := qsn_size base ka gb ub og ct tt vv el fl (show P≤1 by omega) (show N≤1 by omega) mag
  have dv := qsn_eliminate gap two right eq
  obtain ⟨c,i,t,l,hc,hi,ht,hl,code⟩ := qsn_encode alt tt vv side sign zero
  refine ⟨c,i,t,l,max a b,hc,hi,ht,hl,mag,?_⟩
  change 0<qsnY g u c i t l (max a b) ∧ qsnY g u c i t l (max a b)<2^(8*A) ∧
    r∣qsnY g u c i t l (max a b)
  rw [code]
  exact ⟨pos,sz,dv⟩

#print axioms qsn_bit
#print axioms qsn_encode
#print axioms qsn_powers
#print axioms qsn_witness

end FiveSeedForest
