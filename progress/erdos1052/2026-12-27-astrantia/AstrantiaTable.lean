import AstrantiaRatio

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


def astPool : Finset ℕ := {7,13,31,61,103,127,181,223,433,487}
def astHeads (D : Finset ℕ) := D.filter fun s => ¬s∣shiftProduct D
def astR (z : ℕ) : ℕ := if z=53 then 4027 else 61

def astBound (a x h z d : ℕ) := a*astR z*(3*z)*2^31*(21*512*511) ≤
  (2^31+1)*2^d*x*(astR z+1)*(21*512*511)+a*astR z*(3*z)*2^31*2*(h*21*512+8*511)

instance (a x h z d : ℕ) : Decidable (astBound a x h z d) := by
  unfold astBound
  infer_instance

theorem ast_cases :
    ∀ D∈astPool.powerset,shiftProduct D∣2^90*(∏q∈D,q) →
      ∀ z∈({11,17,41,53} : Finset ℕ),∀ d∈({4,5,6,7,8} : Finset ℕ),
      2^d*shiftProduct D<(∏q∈D,q)*(3*z) →
      astBound (∏q∈D,q) (shiftProduct D) (astHeads D).card z d →
      D=({7,13,127} : Finset ℕ) ∧ z=53 ∧ d=7 := by
  decide +kernel

theorem ast_clear {a x h z d : ℕ} (pos : 0<x) (zp : 0<z)
    (lt : (2:ℚ)^d/(3*z)<(a:ℚ)/x)
    (le : (a:ℚ)/x*((astR z:ℚ)/(astR z+1))*(1-2*((h:ℚ)/511+8/(21*512)))≤
      (1+1/(2:ℚ)^31)*(2:ℚ)^d/(3*z)) :
    2^d*x<a*(3*z) ∧ astBound a x h z d := by
  constructor
  · exact_mod_cast (div_lt_div_iff₀ (by positivity) (by positivity)).mp lt
  unfold astBound
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast
  field_simp at le
  linarith only [le]

theorem ast_table {D : Finset ℕ} {z d : ℕ} (sub : D⊆astPool)
    (cap : shiftProduct D∣2^90*(∏ q∈D,q))
    (alt : z=11 ∨ z=17 ∨ z=41 ∨ z=53) (lo : 4≤d) (hi : d≤8)
    (lt : (2:ℚ)^d/(3*z)<arnRatio D)
    (le : arnRatio D*((astR z:ℚ)/(astR z+1))*
      (1-2*(((astHeads D).card:ℚ)/511+8/(21*512)))≤(1+1/(2:ℚ)^31)*(2:ℚ)^d/(3*z)) :
    D={7,13,127} ∧ z=53 ∧ d=7 := by
  have ratio : arnRatio D=((∏q∈D,q : ℕ):ℚ)/(shiftProduct D:ℚ) := by
    unfold arnRatio
    rw [prod_div_distrib]
    change _=((∏q∈D,q : ℕ):ℚ)/((∏q∈D,(q+1) : ℕ):ℚ)
    push_cast
    rfl
  rw [ratio] at lt le
  have pos : 0<shiftProduct D := prod_pos fun q (_ : q∈D) => Nat.succ_pos q
  obtain ⟨l,h⟩ := ast_clear pos (show 0<z by omega) lt le
  apply ast_cases D (mem_powerset.mpr sub) cap z _ d _ l h
  · simpa using alt
  · simp only [mem_insert,mem_singleton]
    omega

#print axioms ast_cases
#print axioms ast_clear
#print axioms ast_table

end FiveSeedForest
