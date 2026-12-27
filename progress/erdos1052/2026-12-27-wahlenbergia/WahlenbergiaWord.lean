import WahlenbergiaCodes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem whg_result {neg : Bool} (base : 1≤R) (op : Odd p) (fac : e=p*r)
    (per : WhgPeriod p D L) (shift : if neg then r+t=m*L else r=m*L+t)
    (xp : X ≡ d*x [MOD 2^R]) (yp : Y ≡ d*y [MOD 2^R]) (hit : UroSigned K p x y) :
    ∃ o : ℕ, o<2 ∧ e%2^R∈whgResult neg R K D m t o d X Y := by
  have same := whg_lift_mem base op fac per shift
  obtain ⟨c,cp,small,eq|eq⟩ := hit
  · exact ⟨0,by decide,mem_biUnion.mpr ⟨_,uro_fiber base op xp yp cp small eq,same⟩⟩
  exact ⟨1,by decide,mem_biUnion.mpr ⟨_,uro_fiber base op yp xp cp small eq,same⟩⟩

theorem whg_rebuild (neg : Bool) (side : KalmiaSide e d j h u q C) (width : R≤j)
    (dd : A ≡ d [MOD 2^R]) (clip : v=min u (2*R)) (t s : ℕ) :
    ∃ i : ℕ, i<2 ∧
      whgX neg i s t v A ≡ A*(if neg then vlsLeft s t u q else uroLeft s t u q) [MOD 2^R] ∧
      whgY neg i s t v A ≡ A*(if neg then vlsRight s t u C else uroRight s t u C) [MOD 2^R] := by
  cases neg
  · exact uro_rebuild side width dd clip t s
  exact vls_rebuild side width dd clip t s

theorem whg_record {neg : Bool} (per : WhgPeriod p D L) (ot : t%2=1)
    (mb : m<2^(b+1)) (db : D<2^(b+1)) (tb : t<2^(b+1)) (bb : 1≤b) (eq : 3*b+1+K=B)
    (vb : v≤2*R) (hi : i<2) (sg : s<2) (ho : o<2)
    (hw : w∈(mhnPrior_quillAll R).filter (fun w => Odd (w+1)))
    (seen : e%2^R∈whgResult neg R K D m t o (w+1) (whgX neg i s t v (w+1)) (whgY neg i s t v (w+1))) :
    e%2^R∈whgAll neg R B := by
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
    dsimp only [whgRow]
    rw [show 2*(D/2)+1=D by omega,show 2*(t/2)+1=t by omega,show B-(3*c+4)=K by omega]
    exact seen

theorem whg_word {neg : Bool} (bad : PoppyBad e d) (side : KalmiaSide e d j h u q C)
    (fac : e=p*r) (per : WhgPeriod p D L) (shift : if neg then r+t=m*L else r=m*L+t)
    (base : 1≤R) (width : R≤j) (ot : t%2=1)
    (mb : m<2^(b+1)) (db : D<2^(b+1)) (tb : t<2^(b+1)) (bb : 1≤b) (eq : 3*b+1+K=B)
    (sg : s<2) (hit : UroSigned K p (if neg then vlsLeft s t u q else uroLeft s t u q)
      (if neg then vlsRight s t u C else uroRight s t u C)) :
    e%2^R∈whgAll neg R B := by
  let w := (d-1)%2^R
  let v := min u (2*R)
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
  obtain ⟨i,hi,xp,yp⟩ := whg_rebuild neg (v:=v) side width dd rfl t s
  obtain ⟨o,ho,seen⟩ := whg_result base both.1 fac per shift xp yp hit
  exact whg_record per ot mb db tb bb eq (min_le_right _ _) hi sg ho
    (mem_filter.mpr ⟨word,both.2⟩) seen

#print axioms whg_result
#print axioms whg_rebuild
#print axioms whg_record
#print axioms whg_word

end FiveSeedForest
