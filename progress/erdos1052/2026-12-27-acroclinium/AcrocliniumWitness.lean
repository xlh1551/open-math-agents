import AcrocliniumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_witness (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (cc : C=zphC e (bayWidth d) u) (hh : H=2^((u+1)/2)) (fac : e=p*r) :
    Odd p ∧ Odd r ∧ u%2=1 ∧ (C=1 ∨ C=2^u) ∧
    ∃ q, (C=2^u → 4*2^u≤q) ∧ 16*q^2<2^u*(p*r) ∧ q ≡ 1+2^u [MOD 8] ∧
      q+2*H*2^(e/2) ≡ 1+2^u+2*C*(2^(e/2))^2 [MOD e] := by
  have keep := bad
  have big := (quill_facts bad).2.2.1
  have odd := (ybl_dmod bad fac).1
  obtain ⟨op,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  have ou : u%2=1 := by have := Nat.odd_iff.mp odd;unfold elmDistance at dist;omega
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨dp,_,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  obtain ⟨q,A,l,side,res,legal,_,scale,_⟩ := dill_data D free fail
  rw [←dist] at side scale
  have ca := (zph_side side).trans cc.symm
  rw [ca] at side
  have alt : C=1 ∨ C=2^u := side.imp And.left And.left
  obtain ⟨de,_,eight⟩ := jade_small_mod dv dp.pos
  have vv : 2^((u+3)/2)=2*H := by
    rw [hh,←pow_succ',show (u+1)/2+1=(u+3)/2 by omega]
  have high : C=2^u → 4*2^u≤q := by
    intro up
    have bl : 2≤2^u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1≤u by omega)
    have upper : padicValNat 2 n < 2*bayWidth d := by
      unfold zphC at cc
      split at cc <;> omega
    have sc : 2*l+4*bayHeight d=padicValNat 2 n+u+4 := by omega
    rw [up] at side
    have large := xrh_upper keep dist side res legal sc upper
    omega
  refine ⟨op,orr,ou,alt,q,high,?_,kalmia_eight side odd (by omega) eight,?_⟩
  · rw [←fac]
    exact oncPrior_kalmia_small side fail (by omega)
  rw [←vv]
  exact qsn_partner side odd de

#print axioms acr_witness

end FiveSeedForest
