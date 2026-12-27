import AlnusAffine

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H J K L M N P δ R T X Y a b c d h i j k m n p q r s t u v w x y : ℕ} {z : ℕ×ℕ} {S : Finset (ℕ×ℕ)}

def alnDensity (p : ℕ) : ℚ := ((p:ℚ)-3)/(p:ℚ)^2

def alnW (p : ℕ) (S : Finset (ℕ×ℕ)) (z : ℕ×ℕ) : ℚ :=
  alnDensity p - (if (z.1%p,z.2%p)∈S then 1 else 0)

theorem aln_density (large : 3<p) :
    0<alnDensity p ∧ alnDensity p≤1 ∧ (p:ℚ)^2*alnDensity p=(p:ℚ)-3 := by
  have big : (3:ℚ)<p := by exact_mod_cast large
  have pos : 0<(p:ℚ)^2 := by positivity
  unfold alnDensity
  exact ⟨div_pos (by linarith) pos,(div_le_iff₀ pos).mpr (by nlinarith),
    mul_div_cancel₀ _ pos.ne'⟩

theorem aln_survivor (hs : AlnHits M δ p S)
    (avoid : ¬allmNorm (M*z.1,M*z.2+1) ≡ δ [MOD p]) :
    alnW p S z=alnDensity p := by
  have miss : (z.1%p,z.2%p)∉S := fun hit => avoid (aln_reduce hs hit)
  rw [alnW,if_neg miss,sub_zero]

theorem aln_prime_avoid (pp : p.Prime) (large : 3<p)
    (hp : h.Prime) (lt : p<h) (shape : allmNorm (M*z.1,M*z.2+1)=4*h+δ) :
    ¬allmNorm (M*z.1,M*z.2+1) ≡ δ [MOD p] := by
  intro hit
  rw [shape] at hit
  have dv : p∣4*h := Nat.add_modEq_right_iff.mp hit
  rcases pp.dvd_mul.mp dv with four|height
  · have le := Nat.le_of_dvd (by decide) four
    have ne : p≠4 := by intro eq;rw [eq] at pp;exact (by decide : ¬Nat.Prime 4) pp
    omega
  exact lt.ne ((Nat.prime_dvd_prime_iff_eq pp hp).mp height)

theorem aln_formula (hs : AlnHits M δ p S) (large : 3<p) (f : ℚ→ℚ) :
    ∑ z∈alnBox p, f (alnW p S z) =
    (p:ℚ)^2*f (alnDensity p) +
      ((p:ℚ)-3)*(f (alnDensity p-1)-f (alnDensity p)) := by
  let c := f (alnDensity p-1)-f (alnDensity p)
  have keep : ((alnBox p).filter (fun z => z∈S))=S := by
    ext z
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hs.sub h,h⟩⟩
  calc
    _ = ∑ z∈alnBox p, (f (alnDensity p) + if z∈S then c else 0) := by
      apply sum_congr rfl
      rintro ⟨i,j⟩ h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      simp only [alnW,Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)]
      by_cases hit : (i,j)∈S
      · rw [if_pos hit,if_pos hit]
        unfold c
        ring
      rw [if_neg hit,if_neg hit,sub_zero,add_zero]
    _ = _ := by
      rw [sum_add_distrib,←sum_filter,keep,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
          hs.card,alnBox,card_product,card_range,Nat.cast_sub large.le,Nat.cast_mul]
      unfold c
      norm_num [pow_two]

#print axioms aln_density
#print axioms aln_survivor
#print axioms aln_prime_avoid
#print axioms aln_formula

end FiveSeedForest
