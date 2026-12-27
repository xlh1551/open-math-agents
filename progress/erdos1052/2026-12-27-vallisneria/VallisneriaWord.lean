import VallisneriaCodes
import VallisneriaNegative

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem vls_rebuild (side : KalmiaSide e d j h u q C) (width : R≤j)
    (dd : D ≡ d [MOD 2^R]) (clip : v=min u (2*R)) (r s : ℕ) :
    ∃ i : ℕ, i<2 ∧ vlsX i s r v D ≡ D*vlsLeft s r u q [MOD 2^R] ∧
      vlsY i s r v D ≡ D*vlsRight s r u C [MOD 2^R] := by
  obtain ⟨uv,ff⟩ := uro_clip clip r
  obtain ⟨i,hi,cc,ll⟩ := uro_decode side width dd uv
  have aa := ((uv.add_left 1).mul_left (2^r)).add cc
  have left := ll.mul_left (2^r)
  rw [mul_left_comm (2^r) D q] at left
  refine ⟨i,hi,?_⟩
  simp only [vlsX, vlsLeft, vlsY, vlsRight]
  split
  · rw [mul_add D (2^r*q)]
    exact ⟨left.add (ff.mul_left D),aa.mul_left D⟩
  exact ⟨left,(aa.add ff).mul_left D⟩

theorem vls_result (base : 1≤R) (op : Odd p) (fac : e=p*r) (shift : r+t=m*(p-1))
    (xp : X ≡ d*x [MOD 2^R]) (yp : Y ≡ d*y [MOD 2^R]) (hit : UroSigned K p x y) :
    ∃ o : ℕ, o<2 ∧ e%2^R∈vlsResult R K m t o d X Y := by
  have same := vls_product_mod base op fac shift
  obtain ⟨c,cp,small,eq|eq⟩ := hit
  · exact ⟨0,by decide,mem_image.mpr ⟨_,uro_fiber base op xp yp cp small eq,same⟩⟩
  exact ⟨1,by decide,mem_image.mpr ⟨_,uro_fiber base op yp xp cp small eq,same⟩⟩

theorem vls_word (bad : PoppyBad e d) (side : KalmiaSide e d j h u q C)
    (fac : e=p*r) (shift : r+t=m*(p-1)) (base : 1≤R) (width : R≤j)
    (mb : m<2^(b+1)) (tb : t<2^(b+1)) (eq : 2*b+1+K=B)
    (sg : s<2) (hit : UroSigned K p (vlsLeft s t u q) (vlsRight s t u C)) :
    e%2^R∈vlsAll R B := by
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
  obtain ⟨i,hi,xp,yp⟩ := vls_rebuild (v:=v) side width dd rfl t s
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

def VlsBranch (p r m t u e j W K : ℕ) : Prop :=
  (r=m*(p-1)+t ∧ 7≤t ∧ u≤Nat.log 2 p+K ∧ t≤Nat.log 2 p+K ∧
    (2*j≤e ∨ u+t≤Nat.log 2 p+K) ∧ W=u) ∨
  (r+t=m*(p-1) ∧ 1≤t ∧ 1≤r ∧ u+t≤Nat.log 2 p+K ∧ W=u+2*t)

def VlsFamily (B e j p W K : ℕ) : Prop :=
  ∃ r m t b : ℕ, p.Prime ∧ e=p*r ∧ m<2^(b+1) ∧ t<2^(b+1) ∧ 2*b+1+K=B ∧
    VlsBranch p r m t (elmDistance e (2*j)) e j W K

theorem vls_mem (bad : PoppyBad e d) (fam : VlsFamily B e (bayWidth d) p W K)
    (base : 1≤R) (br : B≤R) (large : 64*R≤e)
    (fail : e+W+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    e%2^R∈uroShiftAll R B ∨ e%2^R∈vlsAll R B := by
  have width : R≤bayWidth d := by
    have := (quill_facts bad).2.2.2.1
    unfold elmDistance at this
    omega
  obtain ⟨r,m,t,b,pp,fac,mb,tb,eq,branch⟩ := fam
  rcases branch with ⟨shift,tt,du,dt,side,rfl⟩|⟨shift,tt,_,cap,rfl⟩
  · obtain ⟨_,q,C,data,s,sg,hit⟩ := vls_positive bad rfl pp fac shift tt (by omega) du dt side fail
    exact Or.inl (uro_shift_word bad data fac shift base width mb tb eq sg hit)
  obtain ⟨q,C,data,s,sg,hit⟩ := vls_negative bad rfl pp fac shift tt cap fail
  exact Or.inr (vls_word bad data fac shift base width mb tb eq sg hit)

#print axioms vls_rebuild
#print axioms vls_result
#print axioms vls_word
#print axioms vls_mem

end FiveSeedForest
