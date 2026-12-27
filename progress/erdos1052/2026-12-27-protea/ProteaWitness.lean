import ProteaEliminate
import ProteaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def prtDelta (g u C a b : ℕ) : ℕ :=
  elmDistance (g*2^g*a+2^(g/2+(u+3)/2)*2^g+2*C)
    (g*2^g*b+2*C*(2^g)^2+2^(g/2+(u+3)/2))

def prtY (g u c i m : ℕ) : ℕ :=
  prtDelta g u (if c=0 then 1 else 2^u) (if i=0 then m else 0) (if i=0 then 0 else m)

theorem prt_encode (alt : C=1 ∨ C=2^u) (zero : a=0 ∨ b=0) (g : ℕ) :
    ∃ c i : ℕ, c<2 ∧ i<2 ∧ prtY g u c i (max a b)=prtDelta g u C a b := by
  obtain ⟨c,hc,side⟩ : ∃ c : ℕ, c<2 ∧ (if c=0 then 1 else 2^u)=C := by
    rcases alt with lo|hi
    · exact ⟨0,by decide,lo.symm⟩
    exact ⟨1,by decide,hi.symm⟩
  rcases zero with rfl|rfl
  · exact ⟨c,1,hc,by decide,by simp [prtY,side]⟩
  exact ⟨c,0,hc,by decide,by simp [prtY,side]⟩

theorem prt_ct (H : KalmiaSide e d j h u q C)
    (win : u+g≤a ∨ (2*j≤e ∧ g≤a)) : C*2^g≤2^a := by
  rcases win with small|⟨lo,gb⟩
  · apply (Nat.mul_le_mul_right _ (kalmia_limit H).2.1).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) small
  have low : C=1 := by
    rcases H with ⟨cc,_⟩|⟨_,f,x,_,W⟩
    · exact cc
    have := W.split
    have := W.lt
    omega
  rw [low,one_mul]
  exact Nat.pow_le_pow_right (by decide) gb

theorem prt_witness (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (near : p<r) (budget : 3*K+4≤2*A) (large : 2^A≤p)
    (ub : elmDistance e (2*bayWidth d)≤2*K)
    (win : elmDistance e (2*bayWidth d)+(r-p)≤A+K ∨ (2*bayWidth d≤e ∧ r-p≤A+K)) :
    ∃ c i m : ℕ, c<2 ∧ i<2 ∧ m<2^(K+3) ∧
      0<prtY (r-p) (elmDistance e (2*bayWidth d)) c i m ∧
      prtY (r-p) (elmDistance e (2*bayWidth d)) c i m<2^(4*A) ∧
      r∣prtY (r-p) (elmDistance e (2*bayWidth d)) c i m := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let e := padicValNat 2 n
  let j := bayWidth d
  let h := bayHeight d
  let u := elmDistance e (2*j)
  let g := r-p
  have gap : r=p+g := by unfold g;omega
  have gb : g≤A+K := by unfold g;omega
  have no : ¬4*h+Nat.log 2 e≤e+15 := fail.not_ge
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have ou : u%2=1 := by unfold u elmDistance;omega
  obtain ⟨op,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  obtain ⟨dg,gg⟩ := oncPrior_myrtle_distance fac res gap (by omega)
  obtain ⟨dp,_,dv⟩ := (camellia_residue D free).resolve_left no
  obtain ⟨F,m,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  rw [val,←w,←ht] at H
  change KalmiaSide e d j h u q C at H
  have ct := prt_ct (g:=g) (a:=A+K) H win
  obtain ⟨one,two⟩ := oncPrior_myrtle_pair H pp rp op orr fac gap (jade_small_mod dv dp.pos).1
  have small : 16*q^2<2^u*(p*r) := by
    rw [←fac];exact oncPrior_kalmia_small H fail (by omega)
  have alt : C=1 ∨ C=2^u := H.imp And.left And.left
  have ne := prt_nonzero near op gg (by omega) ou alt small
  obtain ⟨a,b,zero,eq⟩ := prt_signed one
  have mag := prt_magnitude budget large gap gb ub ct small zero eq
  obtain ⟨pos,dv⟩ := prt_eliminate pp.pos gap one two ne eq
  have sz := prt_size budget gb ub ct mag
  obtain ⟨c,i,hc,hi,code⟩ := prt_encode alt zero g
  refine ⟨c,i,max a b,hc,hi,mag,?_⟩
  change 0<prtY g u c i (max a b) ∧ prtY g u c i (max a b)<2^(4*A) ∧
    r∣prtY g u c i (max a b)
  rw [code]
  exact ⟨pos,sz,dv⟩

#print axioms prt_encode
#print axioms prt_ct
#print axioms prt_witness

end FiveSeedForest
