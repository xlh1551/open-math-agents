import AuriniaAdvance
import AuriniaCross

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p r z w d k b : ℕ} {S T A : Finset ℕ}

def aurSpent (A X : Finset ℕ) := A.filter fun q => q∣shiftProduct X

def aurAdded (A X : Finset ℕ) := Nat.log2 (shiftProduct X/(∏ q∈aurSpent A X,q))

theorem aur_unique (st : AurState T r w d b A k) {X J : Finset ℕ} {a : ℕ} (sub : J⊆A)
    (price : shiftProduct X=2^a*(∏ q∈J,q)) :
    J=aurSpent A X ∧ a=aurAdded A X := by
  have eq : J=aurSpent A X := by
    ext q
    rw [aurSpent,mem_filter]
    constructor
    · intro h
      exact ⟨sub h,by rw [price];exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i : ℕ => i) h) _⟩
    rintro ⟨m,dv⟩
    obtain ⟨qp,q2⟩ := st.spec q m
    rw [price] at dv
    have no : ¬q∣2^a := fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      (qp.dvd_of_dvd_pow h))
    obtain ⟨s,sm,sd⟩ := qp.prime.exists_mem_finset_dvd ((qp.dvd_mul.mp dv).resolve_left no)
    have same := (Nat.prime_dvd_prime_iff_eq qp (st.spec s (sub sm)).1).mp sd
    exact same.symm ▸ sm
  have pos : 0<∏ q∈J,q := prod_pos fun q qm => (st.spec q (sub qm)).1.pos
  refine ⟨eq,?_⟩
  rw [aurAdded,←eq,price,Nat.mul_div_cancel _ pos,Nat.log2_eq_log_two,
    Nat.log_pow (by decide : 1<2)]

theorem aur_step (C : AurContext p S T r z w d) (st : AurState T r w d b A k) :
    (∃ L : Finset ℕ, L⊆A ∧ r+1=4*z*(∏ q∈L,q) ∧ 2^b≤r ∧ r<2^(b+1)) ∨
    ∃ X J : Finset ℕ, ∃ a : ℕ, J⊆A ∧ shiftProduct X=2^a*(∏ q∈J,q) ∧
      (∀ q∈X, q∈T ∧ AurOption b A q) ∧
      AurState T r w d (b+1) ((A\J)∪X) (k+a) ∧ AurKeep (b+1) z ((A\J)∪X) (k+a) := by
  by_cases inside : r∈aubSmall T (b+1)
  · exact .inl (aur_cross C st inside)
  obtain ⟨j,dv⟩ := aur_reserved C st inside
  have pos : 0<shiftProduct (aurShell T b) := prod_pos fun _ _ => Nat.succ_pos _
  obtain ⟨a,J,sub,price⟩ := aur_extract st.spec pos dv
  have next := aur_advance C st inside sub price
  exact .inr ⟨aurShell T b,J,a,sub,price,fun _ m => aur_option C st inside m,next,aur_keep C next⟩

#print axioms aur_unique
#print axioms aur_step

end FiveSeedForest
