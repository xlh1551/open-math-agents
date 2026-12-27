import UrospermumShiftCount
import UrospermumShiftSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {o A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem uro_shift_result (base : 1≤R) (op : Odd p) (fac : e=p*r) (shift : r=m*(p-1)+t)
    (xp : X ≡ d*x [MOD 2^R]) (yp : Y ≡ d*y [MOD 2^R]) (hit : UroSigned K p x y) :
    ∃ o : ℕ, o<2 ∧ e%2^R∈uroShiftResult R K m t o d X Y := by
  have same := uro_product_mod base op fac shift
  obtain ⟨c,cp,small,eq|eq⟩ := hit
  · exact ⟨0,by decide,mem_image.mpr ⟨_,uro_fiber base op xp yp cp small eq,same⟩⟩
  exact ⟨1,by decide,mem_image.mpr ⟨_,uro_fiber base op yp xp cp small eq,same⟩⟩

theorem uro_shift_word (bad : PoppyBad e d) (side : KalmiaSide e d j h u q C)
    (fac : e=p*r) (shift : r=m*(p-1)+t) (base : 1≤R) (width : R≤j)
    (mb : m<2^(b+1)) (tb : t<2^(b+1)) (eq : 2*b+1+K=B)
    (sg : s<2) (hit : UroSigned K p (uroLeft s t u q) (uroRight s t u C)) :
    e%2^R∈uroShiftAll R B := by
  let w := (d-1)%2^R
  let v := min u (2*R)
  have word := mhnPrior_quill_all_mem (mhnPrior_quinoa_path bad) R
  have both : Odd p ∧ Odd (w+1) := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    have res := D.residue
    have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
    obtain ⟨_,_,_,_,eight,_⟩ := dill_data D free fail
    have md : w%2=(d-1)%2 := (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 base)
    exact ⟨(Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)).1,Nat.odd_iff.mpr (by omega)⟩
  have dd : w+1 ≡ d [MOD 2^R] := by
    have eq := (Nat.mod_modEq (d-1) (2^R)).add_right 1
    rwa [Nat.sub_add_cancel (kalmia_limit side).1] at eq
  obtain ⟨i,hi,xp,yp⟩ := uro_rebuild (v:=v) side width dd rfl t s
  obtain ⟨o,ho,seen⟩ := uro_shift_result base both.1 fac shift xp yp hit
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

def UroShiftFamily (B e j : ℕ) : Prop :=
  let u := elmDistance e (2*j)
  ∃ p r m t b K : ℕ, p.Prime ∧ e=p*r ∧ r=m*(p-1)+t ∧ 7≤t ∧
    m<2^(b+1) ∧ t<2^(b+1) ∧ 2*b+1+K=B ∧
    2^u<2*(p*2^K) ∧ 2^t<2*(p*2^K) ∧ (2*j≤e ∨ 2^t*2^u<2*(p*2^K)) ∧ r*2^u≤256*p*(2^K)^2

theorem uro_shift_mem (bad : PoppyBad e d) (fam : UroShiftFamily B e (bayWidth d))
    (base : 1≤R) (br : B≤R) (large : 64*R≤e) : e%2^R∈uroShiftAll R B := by
  obtain ⟨p,r,m,t,b,K,pp,fac,shift,tt,mb,tb,eq,du,cap,branch,prod⟩ := fam
  obtain ⟨q,C,side⟩ := uro_side bad rfl
  obtain ⟨_,s,sg,hit⟩ := uro_shift_bounds (K:=K) bad rfl side pp fac shift tt (by omega) du cap branch prod
  have width : R≤bayWidth d := by
    have := (quill_facts bad).2.2.2.1
    unfold elmDistance at this
    omega
  exact uro_shift_word bad side fac shift base width mb tb eq sg hit

#print axioms uro_shift_result
#print axioms uro_shift_word
#print axioms uro_shift_mem

end FiveSeedForest
