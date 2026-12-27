import AuriniaRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p r z w d k b : ℕ} {S T A : Finset ℕ}

theorem aur_clear {B h N k : ℕ} (bp : 0<B)
    (le : (N:ℚ)*(1-2*((h:ℚ)/(B+1)+1/(3*B)))≤(1+1/(2:ℚ)^31)*2^k) :
    let den := 3*B*(B+1)
    2^31*N*den≤2^k*(2^31+1)*den+2^31*N*2*(3*B*h+(B+1)) := by
  intro den
  have bp' : 0<(B:ℚ) := by exact_mod_cast bp
  have target : (2:ℚ)^31*N*(3*B*(B+1))≤
      2^k*(2^31+1)*(3*B*(B+1))+2^31*N*2*(3*B*h+(B+1)) := by
    field_simp at le
    linarith only [le]
  unfold den
  exact_mod_cast target

theorem aur_keep (C : AurContext p S T r z w d) (st : AurState T r w d b A k) :
    AurKeep b z A k := by
  refine ⟨aur_ceil C st,?_⟩
  intro big odd
  have le := (aub_bound C.cand big (Nat.odd_iff.mpr odd)).1
  have sub : aubLoss S T (aubSmall T b) b≤
      2*((((A.card+1:ℕ):ℚ)/(↑((2:ℕ)^b)+1))+1/(3*↑((2:ℕ)^b))) := by
    unfold aubLoss
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (aur_heads C st)) (by positivity)) _) (by positivity)
  apply aur_clear (B:=2^b) (h:=A.card+1) (N:=3*z*(∏ q∈A,q)) (by positivity)
  exact (mul_le_mul_of_nonneg_left ((sub_le_sub_left sub 1).trans le)
    (by positivity)).trans (aur_scale C st).2

#print axioms aur_clear
#print axioms aur_keep

end FiveSeedForest
