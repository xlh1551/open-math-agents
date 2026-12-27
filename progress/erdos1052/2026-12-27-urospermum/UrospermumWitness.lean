import UrospermumWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D F K L M P R T X Y a b c d e f h i j k n o p q r s u v w x y : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem uro_bounds (side : KalmiaSide e d j h u q C) (pp : p.Prime)
    (du : u+Nat.log 2 r≤Nat.log 2 p+B) (dr : r+Nat.log 2 r≤Nat.log 2 p+B)
    (prod : u+3*Nat.log 2 r≤Nat.log 2 p+2*B+7)
    (branch : 2*j≤e ∨ u+r+Nat.log 2 r≤Nat.log 2 p+B) :
    let K := B-Nat.log 2 r
    2^u<2*(p*2^K) ∧ 2^r*C<2*(p*2^K) ∧ r*2^u≤256*p*(2^K)^2 := by
  intro K
  have le := Nat.pow_log_le_self 2 pp.ne_zero
  have lim (k : ℕ) (bound : k+Nat.log 2 r≤Nat.log 2 p+B) : 2^k<2*(p*2^K) := by
    have pos := pp.pos
    have xy : 0<p*2^K := by positivity
    calc
      2^k ≤ 2^(Nat.log 2 p+K) := Nat.pow_le_pow_right (by decide) (by unfold K;omega)
      _ ≤ p*2^K := by rw [pow_add];exact Nat.mul_le_mul_right _ le
      _ < 2*(p*2^K) := by omega
  refine ⟨lim _ du,?_,?_⟩
  · rcases side with ⟨rfl,_⟩|⟨rfl,f,a,_,high⟩
    · rw [mul_one];exact lim _ dr
    have := high.split
    have := high.lt
    rw [←pow_add]
    exact lim _ (by omega)
  calc
    r*2^u ≤ 2^(Nat.log 2 r+1)*2^u := Nat.mul_le_mul_right _
      (Nat.lt_pow_succ_log_self (by decide : 1<2) r).le
    _ ≤ 2^(8+Nat.log 2 p+K*2) := by
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold K;omega)
    _ = 256*2^(Nat.log 2 p)*(2^K)^2 := by
      rw [pow_add,pow_add 2 8,pow_mul]
      rfl
    _ ≤ 256*p*(2^K)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 256 le)

theorem uro_word (bad : PoppyBad e d) (side : KalmiaSide e d j h u q C)
    (fac : e=p*r) (base : 1≤R) (width : R≤j) (rb : r<2^(b+1)) (bb : b≤B)
    (sg : s<2) (hit : UroSigned (B-b) p (uroLeft s r u q) (uroRight s r u C)) :
    e%2^R∈uroAll R B := by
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
  obtain ⟨i,hi,xp,yp⟩ := uro_rebuild (v:=v) side width dd rfl r s
  obtain ⟨o,ho,seen⟩ := uro_result base both.1 fac xp yp hit
  have code : (r,v,i,s,o,w)∈uroCodes R b :=
    mem_product.mpr ⟨mem_range.mpr rb,mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)),mem_product.mpr
      ⟨mem_range.mpr hi,mem_product.mpr ⟨mem_range.mpr sg,mem_product.mpr
      ⟨mem_range.mpr ho,mem_filter.mpr ⟨word,both.2⟩⟩⟩⟩⟩⟩
  exact mem_biUnion.mpr ⟨b,mem_range.mpr (Nat.lt_succ_of_le bb),mem_biUnion.mpr ⟨_,code,seen⟩⟩

theorem uro_mem (bad : PoppyBad e d) (fam : UroFamily B e (bayWidth d))
    (base : 1≤R) (br : B≤R) (large : 64*R≤e) : e%2^R∈uroAll R B := by
  obtain ⟨p,r,pp,fac,proper,du,dr,prod,branch⟩ := fam
  obtain ⟨q,C,side⟩ := uro_side bad rfl
  obtain ⟨bound,top,cap⟩ := uro_bounds side pp du dr prod branch
  have ke : 64*(B-Nat.log 2 r)≤e := by omega
  obtain ⟨pos,s,hs,hit⟩ := uro_quotient bad rfl side pp fac proper ke bound top cap
  have width : R≤bayWidth d := by
    have := (quill_facts bad).2.2.2.1
    unfold elmDistance at this
    omega
  exact uro_word bad side fac base width (Nat.lt_pow_succ_log_self (by decide : 1<2) r)
    (by omega) hs hit

#print axioms uro_bounds
#print axioms uro_word
#print axioms uro_mem

end FiveSeedForest
