import AvenaTree

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {b z H : ℕ} {xs : List ℕ} {L : Finset ℕ}

-- Enumerate the remaining products under an integer cap. Repetitions
-- of entries or products would only add work to the screen.
def avnProducts : List ℕ → ℕ → List ℕ
  | [], h => if h=0 then [] else [1]
  | q::l, h => if h=0 then [] else
      avnProducts l h ++ (avnProducts l (h/q)).map (fun n => q*n)

theorem avn_products (pos : ∀ q∈xs.toFinset,0<q) (sub : L⊆xs.toFinset)
    (bound : (∏ q∈L,q)≤H) : (∏ q∈L,q)∈avnProducts xs H := by
  induction xs generalizing H L with
  | nil =>
    have eq : L=∅ := by simpa using sub
    subst L
    rw [prod_empty] at bound ⊢
    simp [avnProducts,show H≠0 by omega]
  | cons q l ih =>
    have nz : H≠0 := ((prod_pos (fun s sm => pos s (sub sm))).trans_le bound).ne'
    rw [avnProducts,if_neg nz,List.mem_append]
    rw [List.toFinset_cons] at pos sub
    have rest : ∀ s∈l.toFinset,0<s := fun s sm => pos _ (mem_insert_of_mem sm)
    by_cases qm : q∈L
    · have qp := pos _ (mem_insert_self ..)
      have small : L.erase q⊆l.toFinset := by
        intro s m
        obtain ⟨ne,sm⟩ := mem_erase.mp m
        exact (mem_insert.mp (sub sm)).resolve_left ne
      have limit : (∏ s∈L.erase q,s)≤H/q := by
        rw [Nat.le_div_iff_mul_le qp,mul_comm,mul_prod_erase L (fun i : ℕ => i) qm]
        exact bound
      exact .inr (List.mem_map.mpr ⟨_,ih rest small limit,mul_prod_erase L (fun i : ℕ => i) qm⟩)
    have small : L⊆l.toFinset := by
      intro s sm
      exact (mem_insert.mp (sub sm)).resolve_left (fun e => qm (e ▸ sm))
    exact .inl (ih rest small bound)

def avnNumber (b n : ℕ) := 2^Nat.log2 (2^(b+1)/n)*n-1

def avnOptions (b : ℕ) (xs : List ℕ) :=
  ((avnProducts xs (2^(b+1))).map (avnNumber b)).filter fun q =>
    decide (2^b≤q ∧ q<2^(b+1) ∧ q∉xs ∧ AurEligible q)

theorem avn_options (b : ℕ) (pos : ∀ q∈xs.toFinset,0<q) :
    aurOptions b xs.toFinset⊆(avnOptions b xs).toFinset := by
  intro q qm
  obtain ⟨J,m,rfl⟩ := mem_image.mp qm
  obtain ⟨jm,bound,lo,hi,out,ok⟩ := mem_filter.mp m
  have prod := avn_products pos (mem_powerset.mp jm) bound
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨_,prod,rfl⟩,
    decide_eq_true ⟨lo,hi,fun h => out (List.mem_toFinset.mpr h),ok⟩⟩

def AvnClear (b z : ℕ) (xs : List ℕ) : Prop :=
  ∀ n∈avnProducts xs (2^(b+1)/(4*z)),
    let r := 4*z*n-1
    2^b≤r → r<2^(b+1) → ¬AurPossible r

instance avnClearDec (b z : ℕ) (xs : List ℕ) : Decidable (AvnClear b z xs) := by
  unfold AvnClear
  infer_instance

theorem avn_clear (pos : ∀ q∈xs.toFinset,0<q) (good : AvnClear b z xs) :
    AurBlocked b z xs.toFinset := by
  intro J jm
  dsimp only
  intro lo hi
  have top : 4*z*(∏ q∈J,q)≤2^(b+1) := by omega
  have nonzero : 0<4*z := by
    have hp : 0<2^b := by positivity
    exact Nat.pos_of_mul_pos_right (show 0<4*z*(∏ q∈J,q) by omega)
  have bound : (∏ q∈J,q)≤2^(b+1)/(4*z) := by
    rw [Nat.le_div_iff_mul_le nonzero,mul_comm]
    exact top
  exact good _ (avn_products pos (mem_powerset.mp jm) bound) lo hi

#print axioms avn_products
#print axioms avn_options
#print axioms avn_clear

end FiveSeedForest
