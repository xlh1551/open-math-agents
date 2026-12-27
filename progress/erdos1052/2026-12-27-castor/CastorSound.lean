import CastorPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t r v w : ℕ} {S : Finset ℕ} {xs : List ℕ}

theorem ctl_sound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (shape : S = crlLabels t) (ht : t = 41 ∨ t = 53) (fuel : ℕ)
    (mode : (w = 2 ∧ 17 ∈ xs.toFinset) ∨ (w = 1 ∧ 2^50 ≤ crdPower n 17))
    (sub : xs.toFinset ⊆ crdOutside n S)
    (small : ∀ p ∈ xs.toFinset, crdPower n p < 2^50)
    (pay : 2^v ∣ ∏ p ∈ xs.toFinset, (crdPower n p+1))
    (last : ∀ p ∈ crdOutside n S \ xs.toFinset, r < crdPower n p) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let A := aubOdd S T * ∏ p ∈ xs.toFinset, (crdPower n p+1)
    let B := 2^m * ∏ p ∈ xs.toFinset, crdPower n p
    cspTree t fuel xs r A B (m-v+w) ≠ true := by
  induction fuel generalizing xs r v with
  | zero => simp [cspTree]
  | succ f ih =>
    intro T m A B ok
    rw [cspTree] at ok
    obtain ⟨slots, ab, branch⟩ := ctl_prefix D large cost mode sub small pay
    change v+10 ≤ m+w at slots
    have off : w ≤ 2 := by rcases mode with h|h <;> omega
    change A < B at ab
    have room : 10 ≤ m-v+w := by omega
    have gap := csp_gap ab room ok
    obtain ⟨q, mem, low, below, left, right, div, out, eq, qp, res⟩ :=
      branch.resolve_left (Nat.sub_pos_iff_lt.mp gap).not_ge
    obtain ⟨qo, fresh⟩ := mem_sdiff.mp mem
    have prev := last q mem
    have spec : ∀ p ∈ xs.toFinset, p.Prime ∧ p ≠ 2 := by
      intro p h
      obtain ⟨pn, avoid⟩ := mem_sdiff.mp (sub h)
      exact ⟨Nat.prime_of_mem_primeFactors pn, fun e => avoid (mem_insert.mpr (Or.inl e))⟩
    have mode' : (w = 2 ∧ 17 ∈ (q::xs).toFinset) ∨ (w = 1 ∧ 2^50 ≤ crdPower n 17) := by
      rw [List.toFinset_cons]
      rcases mode with h|h
      · exact Or.inl ⟨h.1, mem_insert_of_mem h.2⟩
      exact Or.inr h
    have sub' : (q::xs).toFinset ⊆ crdOutside n S := by
      rw [List.toFinset_cons]
      exact insert_subset qo sub
    have small' : ∀ p ∈ (q::xs).toFinset, crdPower n p < 2^50 := by
      rw [List.toFinset_cons]
      intro p h
      rcases mem_insert.mp h with rfl|h
      · exact below
      exact small p h
    have last' : ∀ p ∈ crdOutside n S \ (q::xs).toFinset, q < crdPower n p := by
      rw [List.toFinset_cons]
      intro p h
      obtain ⟨po, miss⟩ := mem_sdiff.mp h
      have old : p ∈ crdOutside n S \ xs.toFinset :=
        mem_sdiff.mpr ⟨po, fun a => miss (mem_insert_of_mem a)⟩
      have prev' := low p old
      rw [eq] at prev'
      by_contra! le
      have peq := (ctl_plain D large cost mode old (le.trans_lt (eq ▸ below))).2.1
      exact miss (mem_insert.mpr (Or.inl (peq.symm.trans (le.antisymm prev'))))
    have pay' (i : ℕ) (hit : 2^i ∣ q+1) :
        2^(v+i) ∣ ∏ p ∈ (q::xs).toFinset, (crdPower n p+1) := by
      rw [List.toFinset_cons, prod_insert fresh, eq, add_comm v i, pow_add]
      exact mul_dvd_mul hit pay
    have budget (i : ℕ) (hit : 2^i ∣ q+1) : i+10 ≤ m-v+w := by
      have h : v+i+10 ≤ m+w := (ctl_prefix D large cost mode' sub' small' (pay' i hit)).1
      omega
    rw [eq] at below prev left right div
    obtain ⟨i, hit, checked⟩ :=
      csp_step ht shape spec qp out res below prev ab room left right div budget ok
    have child := ih mode' sub' small' (pay' i hit) last'
    dsimp only at child
    rw [List.toFinset_cons, prod_insert fresh, prod_insert fresh, eq,
      mul_comm (q+1), mul_comm q, ←mul_assoc, ←mul_assoc] at child
    have bd := budget i hit
    rw [show m-v+w-i = m-(v+i)+w by omega] at checked
    exact child checked

#print axioms ctl_sound

end FiveSeedForest
