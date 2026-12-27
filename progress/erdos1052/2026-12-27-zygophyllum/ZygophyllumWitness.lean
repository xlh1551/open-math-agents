import ZygophyllumEliminate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def zphC (e j u : ℕ) : ℕ := if 2*j≤e then 1 else 2^u

theorem zph_side (side : KalmiaSide e d j h u q C) : C=zphC e j u := by
  unfold zphC
  rcases side with ⟨cc,lo⟩|⟨cc,_,_,_,hi⟩
  · rw [if_pos (by have := lo.split;omega)]
    exact cc
  rw [if_neg (by have := hi.split;have := hi.lt;omega)]
  exact cc

theorem zph_witness (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (cc : C=zphC e (bayWidth d) u) (hh : H=2^((u+1)/2)) (fac : e=p*r) :
    Odd p ∧ Odd r ∧ u%2=1 ∧ (C=1 ∨ C=2^u) ∧
    ∃ q, 16*q^2<2^u*(p*r) ∧ q ≡ 1+2^u [MOD 8] ∧
      q+2*H*2^(e/2) ≡ 1+2^u+2*C*(2^(e/2))^2 [MOD e] := by
  have big := (quill_facts bad).2.2.1
  have odd := (ybl_dmod bad fac).1
  obtain ⟨op,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  have ou : u%2=1 := by have := Nat.odd_iff.mp odd;unfold elmDistance at dist;omega
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨dp,_,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  obtain ⟨obj,k,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : obj.value∣2^(padicValNat 2 n)+1 := by rw [val];exact free.2.1
  obtain ⟨q,A,side⟩ := kalmia_index obj mm least odd dvd
  rw [val,←w,←ht,←dist] at side
  have ca := (zph_side side).trans cc.symm
  rw [ca] at side
  have alt : C=1 ∨ C=2^u := side.imp And.left And.left
  obtain ⟨de,_,eight⟩ := jade_small_mod dv dp.pos
  have vv : 2^((u+3)/2)=2*H := by
    rw [hh,←pow_succ',show (u+1)/2+1=(u+3)/2 by omega]
  refine ⟨op,orr,ou,alt,q,?_,kalmia_eight side odd (by omega) eight,?_⟩
  · rw [←fac]
    exact oncPrior_kalmia_small side fail (by omega)
  rw [←vv]
  exact qsn_partner side odd de

#print axioms zph_side
#print axioms zph_witness

end FiveSeedForest
