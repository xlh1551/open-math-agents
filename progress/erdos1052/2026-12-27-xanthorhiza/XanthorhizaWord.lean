import XanthorhizaRebuild

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem xrh_record (per : WhgPeriod p D L) (ot : t%2=1)
    (mb : m<2^(b+1)) (db : D<2^(b+1)) (tb : t<2^(b+1)) (bb : 1≤b) (eq : 3*b+1+K=B)
    (vb : v≤2*R) (hi : i<2) (sg : s<2) (ho : o<2)
    (hw : w∈(mhnPrior_quillAll R).filter (fun w => Odd (w+1)))
    (seen : e%2^R∈whgResult true R K D m t o (w+1) (xrhX i s t v (w+1)) (xrhY i s t v (w+1))) :
    e%2^R∈xrhFAll R B := by
  cases b with
  | zero => omega
  | succ c =>
    rw [pow_succ] at db tb
    have hdb : D/2<2^(c+1) := by omega
    have htb : t/2<2^(c+1) := by omega
    have code : (t/2,v,i,s,o,w)∈uroCodes R c :=
      mem_product.mpr ⟨mem_range.mpr htb,mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le vb),mem_product.mpr
        ⟨mem_range.mpr hi,mem_product.mpr ⟨mem_range.mpr sg,mem_product.mpr
        ⟨mem_range.mpr ho,hw⟩⟩⟩⟩⟩
    have pair : (m,D/2,t/2,v,i,s,o,w)∈range (2^(c+2)) ×ˢ (range (2^(c+1)) ×ˢ uroCodes R c) :=
      mem_product.mpr ⟨mem_range.mpr mb,mem_product.mpr ⟨mem_range.mpr hdb,code⟩⟩
    refine mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,
      mem_biUnion.mpr ⟨_,pair,?_⟩⟩
    have od := Nat.odd_iff.mp per.1
    dsimp only [xrhFRow]
    rw [show 2*(D/2)+1=D by omega,show 2*(t/2)+1=t by omega,show B-(3*c+4)=K by omega]
    exact seen

theorem xrh_iword (bad : PoppyBad e d) (side : KalmiaSide e d j h u q (2^u))
    (fac : e=p*r) (shift : r+t=m*(p-1)) (base : 1≤R) (width : R≤j)
    (ot : t%2=1) (ou : u%2=1)
    (mb : m<2^(b+1)) (tb : t<2^(b+1)) (eq : 2*b+1+K=B)
    (sg : s<2) (hit : UroSigned K p (xrhLeft s (t-u) (u-t) q) (xrhRight s (t-u) (u-t) u)) :
    e%2^R∈xrhIAll R B := by
  let w := (d-1)%2^R
  let v := min (elmDistance t u) (2*R)
  have word := mhnPrior_quill_all_mem (mhnPrior_quinoa_path bad) R
  have both : Odd p ∧ Odd (w+1) := by
    obtain ⟨n,S,H,free,rfl,fail⟩ := bad
    have res := H.residue
    have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
    obtain ⟨_,_,_,_,eight,_⟩ := dill_data H free fail
    have md : w%2=(d-1)%2 := (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 base)
    exact ⟨(Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)).1,Nat.odd_iff.mpr (by omega)⟩
  have dd : w+1 ≡ d [MOD 2^R] := by
    have eq := (Nat.mod_modEq (d-1) (2^R)).add_right 1
    rwa [Nat.sub_add_cancel (kalmia_limit side).1] at eq
  obtain ⟨i,hi,xp,yp⟩ := xrh_rebuild (v:=v) side width dd rfl ot ou s
  obtain ⟨o,ho,seen⟩ := vls_result base both.1 fac shift xp yp hit
  have code : (t,v,i,s,o,w)∈uroCodes R b :=
    mem_product.mpr ⟨mem_range.mpr tb,mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)),mem_product.mpr
      ⟨mem_range.mpr hi,mem_product.mpr ⟨mem_range.mpr sg,mem_product.mpr
      ⟨mem_range.mpr ho,mem_filter.mpr ⟨word,both.2⟩⟩⟩⟩⟩⟩

  have pair : (m,t,v,i,s,o,w)∈range (2^(b+1)) ×ˢ uroCodes R b :=
    mem_product.mpr ⟨mem_range.mpr mb,code⟩
  rw [show K=B-(2*b+1) by omega] at seen
  exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,
    mem_biUnion.mpr ⟨_,pair,seen⟩⟩

theorem xrh_fword (bad : PoppyBad e d) (side : KalmiaSide e d j h u q (2^u))
    (fac : e=p*r) (per : WhgPeriod p D L) (shift : r+t=m*L)
    (base : 1≤R) (width : R≤j) (ot : t%2=1) (ou : u%2=1)
    (mb : m<2^(b+1)) (db : D<2^(b+1)) (tb : t<2^(b+1)) (bb : 1≤b) (eq : 3*b+1+K=B)
    (sg : s<2) (hit : UroSigned K p (xrhLeft s (t-u) (u-t) q) (xrhRight s (t-u) (u-t) u)) :
    e%2^R∈xrhFAll R B := by
  let w := (d-1)%2^R
  let v := min (elmDistance t u) (2*R)
  have word := mhnPrior_quill_all_mem (mhnPrior_quinoa_path bad) R
  have both : Odd p ∧ Odd (w+1) := by
    obtain ⟨n,S,H,free,rfl,fail⟩ := bad
    have res := H.residue
    have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
    obtain ⟨_,_,_,_,eight,_⟩ := dill_data H free fail
    have md : w%2=(d-1)%2 := (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 base)
    exact ⟨(Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)).1,Nat.odd_iff.mpr (by omega)⟩
  have dd : w+1 ≡ d [MOD 2^R] := by
    have eq := (Nat.mod_modEq (d-1) (2^R)).add_right 1
    rwa [Nat.sub_add_cancel (kalmia_limit side).1] at eq
  obtain ⟨i,hi,xp,yp⟩ := xrh_rebuild (v:=v) side width dd rfl ot ou s
  obtain ⟨o,ho,seen⟩ := whg_result (neg:=true) base both.1 fac per shift xp yp hit
  exact xrh_record per ot mb db tb bb eq (min_le_right _ _) hi sg ho
    (mem_filter.mpr ⟨word,both.2⟩) seen

#print axioms xrh_record
#print axioms xrh_iword
#print axioms xrh_fword

end FiveSeedForest
