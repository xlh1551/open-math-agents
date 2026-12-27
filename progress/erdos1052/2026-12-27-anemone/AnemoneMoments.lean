import AnemoneIncidence

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {M j p q J : ℕ}

theorem anm_linear (pp : p.Prime) (pm : ¬p∣M) :
    (J:ℚ)*angRate p-2 ≤ (∑ i∈Icc 1 J,anmZ M j p i) ∧
    (∑ i∈Icc 1 J,anmZ M j p i) ≤ (J:ℚ)*angRate p+2 := by
  have low : (∑ _t∈angRoots p,((J:ℚ)/p-1)) ≤
      ∑ t∈angRoots p,((anmHits M j p t J).card:ℚ) :=
    sum_le_sum fun _ _ => anm_lower pp pm
  have hi : (∑ t∈angRoots p,((anmHits M j p t J).card:ℚ)) ≤
      ∑ _t∈angRoots p,((J:ℚ)/p+1) :=
    sum_le_sum fun _ _ => anm_upper pp pm
  rw [anm_first]
  have count : ((angRoots p).card:ℚ)≤2 := by exact_mod_cast ang_two pp
  rw [sum_const,nsmul_eq_mul] at low hi
  unfold angRate
  simp only [div_eq_mul_inv] at low hi ⊢
  constructor <;> linarith only [low,hi,count]

theorem anm_cross (pp : p.Prime) (pm : ¬p∣M) (qq : q.Prime) (qm : ¬q∣M) (ne : p≠q) :
    (∑ i∈Icc 1 J,anmZ M j p i*anmZ M j q i) ≤ (J:ℚ)*angRate p*angRate q+4 := by
  rw [anm_second]
  have count : ((angRoots p).card:ℚ)*(angRoots q).card ≤ 4 := by
    exact_mod_cast (show (angRoots p).card*(angRoots q).card≤4 from Nat.mul_le_mul (ang_two pp) (ang_two qq))
  calc
    _ ≤ ∑ _t∈angRoots p,∑ _u∈angRoots q,((J:ℚ)/(p*q)+1) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => anm_joint pp pm qq qm ne
    _ = (J:ℚ)*angRate p*angRate q + ((angRoots p).card:ℚ)*(angRoots q).card := by
      simp only [sum_const,nsmul_eq_mul,angRate,div_eq_mul_inv,mul_inv]
      ring
    _ ≤ _ := add_le_add le_rfl count

theorem anm_raw (pp : p.Prime) (pm : ¬p∣M) (qq : q.Prime) (qm : ¬q∣M) :
    (∑ i∈Icc 1 J,anmZ M j p i*anmZ M j q i) ≤
    (J:ℚ)*angRate p*angRate q+4+(if p=q then 2*J*angRate p else 0) := by
  by_cases eq : p=q
  · subst q
    rw [if_pos rfl]
    have twice : (∑ i∈Icc 1 J,anmZ M j p i*anmZ M j p i) ≤
        2*(∑ i∈Icc 1 J,anmZ M j p i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      obtain ⟨lo,hi⟩ := anm_range (M:=M) (j:=j) (i:=i) pp
      exact mul_le_mul_of_nonneg_right hi lo
    have pos := mul_nonneg (show (0:ℚ)≤J from Nat.cast_nonneg _) (sq_nonneg (angRate p))
    linarith only [twice,pos,(anm_linear (j:=j) (J:=J) pp pm).2]
  rw [if_neg eq,add_zero]
  exact anm_cross pp pm qq qm eq

theorem anm_center (pp : p.Prime) (pm : ¬p∣M) (pl : 8192≤p)
    (qq : q.Prime) (qm : ¬q∣M) (ql : 8192≤q) :
    (∑ i∈Icc 1 J,(anmZ M j p i-angRate p)*(anmZ M j q i-angRate q)) ≤
    (if p=q then 2*(J:ℚ)*angRate p else 0)+8 := by
  have raw := anm_raw (j:=j) (J:=J) pp pm qq qm
  have l := mul_le_mul_of_nonneg_right (anm_linear (j:=j) (J:=J) pp pm).1 (andm_rate q)
  have r := mul_le_mul_of_nonneg_left (anm_linear (j:=j) (J:=J) qq qm).1 (andm_rate p)
  have expand (i : ℕ) :
      (anmZ M j p i-angRate p)*(anmZ M j q i-angRate q) =
      anmZ M j p i*anmZ M j q i - anmZ M j p i*angRate q -
      angRate p*anmZ M j q i + angRate p*angRate q := by ring
  have card : (Icc 1 J).card = J := by simp [Nat.card_Icc]
  simp only [expand,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,nsmul_eq_mul,card]
  linarith only [raw,l,r,andm_small pp pl,andm_small qq ql]

#print axioms anm_linear
#print axioms anm_cross
#print axioms anm_raw
#print axioms anm_center

end FiveSeedForest
