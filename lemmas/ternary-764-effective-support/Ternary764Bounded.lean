import Ternary764Scalar
import Ternary764Uniform
import Mathlib.Data.Finset.Sort
open Finset
namespace Ternary764

theorem bounded_support (K : ℕ) : ∃ A : ℕ, ∀ a k : ℕ, ∀ S : Finset ℕ,
    Completion (2^a+1) k S → S.card≤K → a≤A := by
  classical
  choose cutoff spec using fun m => bounded_tuples m (3^764+1) (by positivity)
  refine ⟨(Finset.range (K+1)).sup cutoff,?_⟩
  intro a k S H size
  obtain ⟨T,sub,h,v,cap,eq⟩ := exact_component (Nat.succ_pos _) H
  have point : ∀q∈T,0<q := fun q qm => (H.primes q (sub qm)).1.pos
  have norm := normalize_component point cap eq
  let e := (T.orderIsoOfFin rfl).toEquiv
  let f : Fin T.card → ℕ := fun i => (e i).val
  have prod : (∏i,ratio (f i))=∏q∈T,ratio q := by
    change (∏i,(fun q : T => ratio (q:ℕ)) (e i))=_
    apply (e.prod_comp (fun q : T => ratio (q:ℕ))).trans
    exact (Finset.prod_attach T ratio)
  have bound := spec T.card a (h-a) v f (fun i => point _ (e i).property) (by rw [prod]; exact norm)
  have small := (Finset.card_le_card sub).trans size
  exact bound.trans (Finset.le_sup (f:=cutoff) (Finset.mem_range.mpr (by omega)))

theorem growing_support (K : ℕ) : ∃ P : ℕ, ∀ t d k : ℕ, P<d → ∀ S : Finset ℕ,
    Completion (binarySeed t d) k S → K<S.card := by
  obtain ⟨A,limit⟩ := bounded_support K
  refine ⟨A,?_⟩
  intro t d k large S H
  by_contra! small
  have upper := limit (8*2^t*d) k S H small
  have ge : d≤8*2^t*d := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- For the fixed-level challenge it suffices to find a uniformly small completion
whenever any completion exists, beyond a threshold allowed to depend on the level. -/
theorem iff_bounded_witness (t : ℕ) :
    (∃ P : ℕ, ∀ p : ℕ, p.Prime → p≠2 → P<p → ∀ (S : Finset ℕ) (k : ℕ),
      ¬Completion (binarySeed t p) k S) ↔
    (∃ P K : ℕ, ∀ p : ℕ, p.Prime → p≠2 → P<p → ∀ (S : Finset ℕ) (k : ℕ),
      Completion (binarySeed t p) k S →
      ∃ (T : Finset ℕ) (j : ℕ), Completion (binarySeed t p) j T ∧ T.card≤K) := by
  constructor
  · rintro ⟨P,empty⟩
    exact ⟨P,0,fun p hp p2 above S k H => False.elim (empty p hp p2 above S k H)⟩
  · rintro ⟨P,K,small⟩
    obtain ⟨A,grow⟩ := growing_support K
    refine ⟨max P A,?_⟩
    intro p hp p2 above S k H
    obtain ⟨T,j,hT,cap⟩ := small p hp p2 ((le_max_left ..).trans_lt above) S k H
    exact (not_le_of_gt (grow t p j ((le_max_right ..).trans_lt above) T hT)) cap
end Ternary764
