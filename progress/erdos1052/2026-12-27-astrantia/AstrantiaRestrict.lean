import AstrantiaFree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {a j k q r : ℕ} {U T W H : Finset ℕ}

theorem ast_cut (free : AstFree U) (sub : H⊆U) (dv : a∣2^j*(∏ q∈U,q))
    (keep : ∀ q∈U,q∣a → q∈H) : a∣2^j*(∏ q∈H,q) := by
  have co : Nat.Coprime a (∏ q∈U \ H,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q m
    obtain ⟨qm,no⟩ := mem_sdiff.mp m
    exact ((free.spec q qm).2.1.coprime_iff_not_dvd.mpr (fun h => no (keep q qm h))).symm
  rw [←prod_sdiff sub,←mul_assoc] at dv
  rw [mul_comm (2^j),mul_assoc] at dv
  exact co.dvd_of_dvd_mul_left dv

theorem ast_extract (free : AstFree U) (sub : H⊆U) (dv : a∣shiftProduct U)
    (keep : ∀ q∈U,q∣a → q∈H) (pos : 0<a) (bound : a≤2^k) :
    a∣2^k*(∏ q∈H,q) := by
  obtain ⟨j,cut⟩ := free.div
  exact ast_short (ast_cut free sub (dv.trans cut) keep) pos bound

theorem ast_no_parent (free : AstFree U) (sub : T⊆U) (rm : r∈U) (out : r∉T)
    (qm : q∈U) (dv : q∣r+1) : ¬q∣shiftProduct T := by
  intro hit
  have qp := (free.spec q qm).2.1
  obtain ⟨s,sm,sd⟩ :=
    qp.prime.exists_mem_finset_dvd (show q∣∏ i∈T,(i+1) from hit)
  exact out ((ast_unique free (sub sm) rm qm sd dv) ▸ sm)

theorem ast_terminal (free : AstFree U) (sub : W⊆U)
    (terminal : r∈arn_terminals W) (all : ∀ q∈U,q∣r+1 → q∈W) :
    ∃ v : ℕ,3≤v ∧ Odd v ∧ r+1=2^v := by
  obtain ⟨rm,no⟩ := mem_filter.mp terminal
  have own := sub rm
  obtain ⟨big,_,res⟩ := free.spec r own
  obtain ⟨j,cap⟩ := free.div
  have hit : r+1∣shiftProduct U := dvd_prod_of_mem (fun i : ℕ => i+1) own
  have two := ast_cut free (empty_subset U) (hit.trans cap)
    (fun q m h => (no q (all q m h) h).elim)
  rw [prod_empty,mul_one] at two
  obtain ⟨v,_,rv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp two
  have hi : 3≤v := by
    have h : 2^3≤(2:ℕ)^v := by omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  have odd : Odd v := by
    apply Nat.odd_iff.mpr
    by_contra h
    have even : v=2*(v/2) := by omega
    have same := (show Nat.ModEq 3 (2^2) 1 by decide).pow (v/2)
    rw [←pow_mul,←even,one_pow,←rv] at same
    change (r+1)%3=1 at same
    omega
  exact ⟨v,hi,odd,rv⟩

#print axioms ast_cut
#print axioms ast_extract
#print axioms ast_no_parent
#print axioms ast_terminal

end FiveSeedForest
