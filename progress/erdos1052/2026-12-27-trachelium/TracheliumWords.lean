import TracheliumFiber

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {R U N m g u e d h j p q s : ℕ}

attribute [local irreducible] mhnPrior_quillAll

abbrev TclZeroCode := ℕ × ℕ × ℕ × ℕ

def tclRoot (m u s : ℕ) := tgtSign s (2^(((u+1)/2)/m))

noncomputable def tclZeroCodes (R U N : ℕ) :=
  range (N+1) ×ˢ (range (U+1) ×ˢ (range 2 ×ˢ mhnPrior_quillAll (R+R)))

noncomputable def tclZeroRow (R : ℕ) (x : TclZeroCode) :=
  tclFiber R R x.1 (x.2.1+2-x.1) x.2.1 (x.2.2.2+1) (tclRoot x.1 x.2.1 x.2.2.1)

noncomputable def tclZeros (R U N : ℕ) := (tclZeroCodes R U N).biUnion (tclZeroRow R)

theorem tcl_zeros_subset (R U N : ℕ) : tclZeros R U N ⊆ range (2^R) := by
  intro x hx
  obtain ⟨_,_,row⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp row).1

theorem tcl_zeros_sharp (R U N : ℕ) :
    (tclZeros R U N).card≤2*(N+1)*(U+1)*776057*2^((10*R+17)/18) := by
  have bd (x : TclZeroCode) : (tclZeroRow R x).card≤1 := tcl_fiber_card _ _ _ _ _ _ _
  unfold tclZeros
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=tclZeroCodes R U N) (fun x _ => bd x)).trans
  rw [sum_const,smul_eq_mul,mul_one,tclZeroCodes]
  simp only [card_product,card_range]
  have words := mhn_words (R+R)
  rw [show 5*(R+R)=10*R by omega] at words
  apply (Nat.mul_le_mul_left (N+1) (Nat.mul_le_mul_left (U+1) (Nat.mul_le_mul_left 2 words))).trans
  exact le_of_eq (by ring)

theorem tcl_zeros_card (R U N : ℕ) :
    (tclZeros R U N).card≤4*(N+1)^3*(U+1)*776057*2^((10*R+17)/18) := by
  apply (tcl_zeros_sharp R U N).trans
  have cube : N+1≤(N+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos N) (by decide : 1≤3)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (by decide) cube)))

theorem tcl_word (bad : PoppyBad e d) (low : PeonyLower e d j h u q)
    (base : 1≤R) (width : R+R≤j) (le : u≤U) (mn : m≤N) (ms : 0<2*m) (cap : 2*m≤2^R)
    (ou : u%2=1) (sg : s<2) (gap : g=u+2-m) (fac : e=p*(m*p+g))
    (line : TclLine m g u p q (tclRoot m u s)) : e%2^R∈tclZeros R U N := by
  let w := (d-1)%2^(R+R)
  have word := mhnPrior_quill_all_mem (mhnPrior_quinoa_path bad) (R+R)
  have code : (m,u,s,w)∈tclZeroCodes R U N :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le mn),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le le),mem_product.mpr ⟨mem_range.mpr sg,word⟩⟩⟩
  have od : Odd (w+1) := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    obtain ⟨_,_,_,_,eight,_⟩ := dill_data D free fail
    have hit : w%2=(d-1)%2 := (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 (by omega : 1≤R+R))
    exact Nat.odd_iff.mpr (by omega)
  have dd : w+1 ≡ d [MOD 2^(R+R)] := by
    have same := (Nat.mod_modEq (d-1) (2^(R+R))).add_right 1
    rwa [Nat.sub_add_cancel low.big.le] at same
  have md := (((dd.pow 2).mul_left (2^u)).add_right 1).trans
    ((low.main.of_dvd (pow_dvd_pow 2 width)).trans (dd.mul_right q).symm)
  apply mem_biUnion.mpr
  refine ⟨_,code,?_⟩
  change e%2^R∈tclFiber R R m (u+2-m) u (w+1) (tclRoot m u s)
  rw [←gap,fac]
  exact tcl_fiber_mem ms cap od ou line md

#print axioms tcl_zeros_subset
#print axioms tcl_zeros_sharp
#print axioms tcl_zeros_card
#print axioms tcl_word

end FiveSeedForest
