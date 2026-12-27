import AnthyllisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p : ℕ} {z : ℕ×ℕ}

def atrHits (p : ℕ) : Finset ℕ :=
  if p%3=2 then {0,2} else {0}

def atrW (p : ℕ) (z : ℕ×ℕ) : ℚ :=
  if z.1%p∈atrHits p then -1 else atyRate p

theorem atr_hits (big : 8192≤p) :
    atrHits p⊆range p ∧ ((atrHits p).card:ℚ)=atyA p := by
  constructor
  · intro t ht
    simp only [atrHits] at ht
    split at ht <;> simp only [mem_insert,mem_singleton] at ht <;> exact mem_range.mpr (by omega)
  by_cases h : p%3=2 <;> simp [atrHits,atyA,h]

theorem atr_survive (big : 8192≤p) (no : ¬p∣z.1) (two : p%3=2 → ¬z.1 ≡ 2 [MOD p]) :
    atrW p z=atyRate p := by
  have nz : z.1%p≠0 := fun h => no (Nat.dvd_of_mod_eq_zero h)
  have ne (h : p%3=2) : z.1%p≠2 := by
    intro eq
    exact two h (show z.1%p=2%p by rw [Nat.mod_eq_of_lt (by omega : 2<p),eq])
  by_cases h : p%3=2
  · simp [atrW,atrHits,h,nz,ne h]
  simp [atrW,atrHits,h,nz]

theorem atr_abs (big : 8192≤p) (z : ℕ×ℕ) : |atrW p z|≤1 := by
  obtain ⟨lo,hi⟩ := aty_rate big
  have large : 8192≤(p:ℚ) := by exact_mod_cast big
  have endpt : (3:ℚ)/p≤1 :=
    (div_le_iff₀ (by linarith only [large] : (0:ℚ)<p)).mpr (by linarith only [large])
  unfold atrW
  split
  · norm_num
  rw [abs_of_nonneg lo]
  exact hi.trans endpt

-- Use the complete-box decomposition of AlnusWeight, with the second coordinate free.
theorem atr_formula (big : 8192≤p) (f : ℚ→ℚ) :
    (∑ z∈alnBox p,f (atrW p z)) =
    (p:ℚ)*(((p:ℚ)-atyA p)*f (atyRate p) + atyA p*f (-1)) := by
  let c := f (-1)-f (atyRate p)
  let S := atrHits p ×ˢ range p
  have keep : ((alnBox p).filter fun z => z∈S)=S := by
    ext z
    refine mem_filter.trans ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,j⟩ := mem_product.mp h
    exact mem_product.mpr ⟨(atr_hits big).1 i,j⟩
  calc
    _ = ∑ z∈alnBox p,(f (atyRate p) + if z∈S then c else 0) := by
      apply sum_congr rfl
      intro z hz
      obtain ⟨i,j⟩ := mem_product.mp hz
      simp only [atrW,S,mem_product,j,and_true,Nat.mod_eq_of_lt (mem_range.mp i)]
      unfold c
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib,←sum_filter,keep,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      simp only [alnBox,S,card_product,card_range,Nat.cast_mul,(atr_hits big).2,c]
      ring

#print axioms atr_hits
#print axioms atr_survive
#print axioms atr_abs
#print axioms atr_formula

end FiveSeedForest
