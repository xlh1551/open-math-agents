import RudbeckiaSigns
import RudbeckiaEliminate
import RudbeckiaEndpoint
import RudbeckiaPositive
import RudbeckiaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def rdkDelta (g C T V E F P N a b : ℕ) : ℕ :=
  let J := 4*C*T^3*P+2*E+g*b
  let W := 4*C*T^3*N+4*C+2*F+g*a
  elmDistance (J^2+W^2+4*T^5*V^2*N) (2*J*W+4*T^5*V^2*P)

def rdkY (g u c i t l m : ℕ) : ℕ :=
  let T := 2^(g/2)
  let V := 2^((u+3)/2)
  rdkDelta g (if c=0 then 1 else 2^u) T V
    (if i=0 then V*T else 0) (if i=0 then 0 else V*T)
    (if t=0 then 1 else 0) (if t=0 then 0 else 1)
    (if l=0 then m else 0) (if l=0 then 0 else m)

theorem rdk_encode (alt : C=1 ∨ C=2^u) (tt : T=2^(g/2)) (vv : V=2^((u+3)/2))
    (side : (E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T))
    (sign : (P=1 ∧ N=0) ∨ (P=0 ∧ N=1)) (zero : a=0 ∨ b=0) :
    ∃ c i t l : ℕ, c<2 ∧ i<2 ∧ t<2 ∧ l<2 ∧
      rdkY g u c i t l (max a b)=rdkDelta g C T V E F P N a b := by
  obtain ⟨c,hc,hC⟩ : ∃ c : ℕ, c<2 ∧ (if c=0 then 1 else 2^u)=C := by
    rcases alt with lo|hi
    · exact ⟨0,by decide,lo.symm⟩
    exact ⟨1,by decide,hi.symm⟩
  obtain ⟨i,hi,hE,hF⟩ := qsn_bit side
  obtain ⟨t,ht,hP,hN⟩ := qsn_bit sign
  obtain ⟨l,hl,ha,hb⟩ := qsn_bit (v:=max a b) (x:=a) (y:=b) (by omega)
  refine ⟨c,i,t,l,hc,hi,ht,hl,?_⟩
  simp only [rdkY,←tt,←vv,hC,hE,hF,hP,hN,ha,hb]

theorem rdk_witness (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (_lt : p<r) (near : r<2*p) (base : 7≤A) (ka : K≤A) (large : 2^A≤p)
    (win : elmDistance e (2*bayWidth d)+2*(2*p-r)≤2*K+1) :
    ∃ c i t l m : ℕ, c<2 ∧ i<2 ∧ t<2 ∧ l<2 ∧ m<2^(K+1) ∧
      0<rdkY (2*p-r) (elmDistance e (2*bayWidth d)) c i t l m ∧
      rdkY (2*p-r) (elmDistance e (2*bayWidth d)) c i t l m<2^(8*A) ∧
      r∣rdkY (2*p-r) (elmDistance e (2*bayWidth d)) c i t l m := by
  have big := (quill_facts bad).2.2.1
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let e := padicValNat 2 n
  let j := bayWidth d
  let h := bayHeight d
  let u := elmDistance e (2*j)
  let g := 2*p-r
  let T := 2^(g/2)
  let V := 2^((u+3)/2)
  have gap : 2*p=r+g := by unfold g;omega
  have no : ¬4*h+Nat.log 2 e≤e+15 := fail.not_ge
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have ou : u%2=1 := by unfold u elmDistance;omega
  obtain ⟨op,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  have og : g%2=1 := by have := Nat.odd_iff.mp orr;omega
  obtain ⟨dp,path,dv⟩ := (camellia_residue D free).resolve_left no
  obtain ⟨obj,m,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : obj.value∣2^e+1 := by rw [val];exact free.2.1
  obtain ⟨q,C,H⟩ := kalmia_index obj mm least odd dvd
  rw [val,←w,←ht] at H
  change KalmiaSide e d j h u q C at H
  have ct := (kalmia_limit H).2.1
  have small : 16*q^2<2^u*(p*r) := by
    rw [←fac];exact oncPrior_kalmia_small H fail (by omega)
  have alt : C=1 ∨ C=2^u := H.imp And.left And.left
  obtain ⟨de,_,eight⟩ := jade_small_mod dv dp.pos
  have md := qsn_partner H odd de
  have one := md.of_dvd (show p∣e by rw [show e=p*r from fac];exact dvd_mul_right _ _)
  have two := md.of_dvd (show r∣e by rw [show e=p*r from fac];exact dvd_mul_left _ _)
  have eq8 := kalmia_eight H odd (by omega) eight
  have tt : T=2^(g/2) := rfl
  have vv : V=2^((u+3)/2) := rfl
  have four : 4∣V := pow_dvd_pow 2 (show 2≤(u+3)/2 by omega)
  have vl : V≤2*2^u := by
    rw [vv,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨E,F,side,left⟩ := rdk_left pp op orr fac gap tt one
  obtain ⟨P,N,sign,right⟩ := rdk_right rp orr odd fac gap tt
  obtain ⟨a,b,zero,eq⟩ := prt_signed left
  have el : E≤V*T := by change (E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T) at side;omega
  have fl : F≤V*T := by change (E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T) at side;omega
  have ql := rdk_quotient ou near small
  have qv : 8*q<p*V := by
    rw [vv,show (u+3)/2=(u+1)/2+1 by omega,pow_succ,←mul_assoc]
    omega
  have strict := rdk_endpoint D free fail H rfl ou big path eight
  have mag := rdk_magnitude base ka large win og ou ct tt vv el fl ql zero eq
  have pos := rdk_positive op og (rdk_not_three fac res gap)
    (by positivity : 0<2^u) (by unfold V;positivity : 0<V) tt four vl alt eq8 strict
    side sign qv zero eq
  have sz := rdk_size base ka win og ou ct tt vv el fl (show P≤1 by omega) (show N≤1 by omega) mag
  have dv := rdk_eliminate gap two right eq
  obtain ⟨c,i,t,l,hc,hi,ht,hl,code⟩ := rdk_encode alt tt vv side sign zero
  refine ⟨c,i,t,l,max a b,hc,hi,ht,hl,mag,?_⟩
  change 0<rdkY g u c i t l (max a b) ∧ rdkY g u c i t l (max a b)<2^(8*A) ∧
    r∣rdkY g u c i t l (max a b)
  rw [code]
  exact ⟨pos,sz,dv⟩

#print axioms rdk_encode
#print axioms rdk_witness

end FiveSeedForest
