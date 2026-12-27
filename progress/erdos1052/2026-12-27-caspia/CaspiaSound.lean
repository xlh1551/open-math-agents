import CaspiaStep

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t r v : ℕ} {S : Finset ℕ} {xs : List ℕ}

theorem csp_sound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s)
    (shape : S = crlLabels t) (ht : t = 41 ∨ t = 53) (fuel : ℕ)
    (sub : xs.toFinset ⊆ crdOutside n S)
    (small : ∀ p ∈ xs.toFinset, crdPower n p < 2^50)
    (pay : 2^v ∣ ∏ p ∈ xs.toFinset, (crdPower n p+1))
    (last : ∀ p ∈ crdOutside n S \ xs.toFinset, r < crdPower n p) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let A := aubOdd S T * ∏ p ∈ xs.toFinset, (crdPower n p+1)
    let B := 2^m * ∏ p ∈ xs.toFinset, crdPower n p
    cspTree t fuel xs r A B (m-v) ≠ true := by
  induction fuel generalizing xs r v with
  | zero => simp [cspTree]
  | succ f ih =>
    intro T m A B ok
    rw [cspTree] at ok
    obtain ⟨slots, ab, branch⟩ := cne_prefix D large cost high sub small pay
    change v+10 ≤ m at slots
    change A < B at ab
    have room : 10 ≤ m-v := by omega
    have gap := csp_gap ab room ok
    obtain ⟨q, mem, low, below, left, right, div, out, eq, qp, res⟩ :=
      branch.resolve_left (Nat.sub_pos_iff_lt.mp gap).not_ge
    obtain ⟨qo, fresh⟩ := mem_sdiff.mp mem
    have prev := last q mem
    have spec : ∀ p ∈ xs.toFinset, p.Prime ∧ p ≠ 2 := by
      intro p h
      obtain ⟨_, _, pr, mod⟩ := cne_plain D large cost high (sub h) (small p h)
      exact ⟨pr, by omega⟩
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
      have prev' := low p (mem_sdiff.mpr ⟨po, fun a => miss (mem_insert_of_mem a)⟩)
      rw [eq] at prev'
      by_contra! le
      have peq := (cne_plain D large cost high po (le.trans_lt (eq ▸ below))).2.1
      exact miss (mem_insert.mpr (Or.inl (peq.symm.trans (le.antisymm prev'))))
    have pay' (i : ℕ) (hit : 2^i ∣ q+1) :
        2^(v+i) ∣ ∏ p ∈ (q::xs).toFinset, (crdPower n p+1) := by
      rw [List.toFinset_cons, prod_insert fresh, eq, add_comm v i, pow_add]
      exact mul_dvd_mul hit pay
    have budget (i : ℕ) (hit : 2^i ∣ q+1) : i+10 ≤ m-v := by
      have h : v+i+10 ≤ m := (cne_prefix D large cost high sub' small' (pay' i hit)).1
      omega
    rw [eq] at below prev left right div
    obtain ⟨i, hit, checked⟩ :=
      csp_step ht shape spec qp out res below prev ab room left right div budget ok
    have child := ih sub' small' (pay' i hit) last'
    dsimp only at child
    rw [List.toFinset_cons, prod_insert fresh, prod_insert fresh, eq,
      mul_comm (q+1), mul_comm q, ←mul_assoc, ←mul_assoc, ←Nat.sub_sub] at child
    exact child checked

theorem csp_live (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s)
    (shape : S = crlLabels t) (ht : t = 41 ∨ t = 53) (fuel : ℕ) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    cspTree t fuel [] 1 (aubOdd S T) (2^m) m ≠ true := by
  have first : ∀ p ∈ crdOutside n S \ ([] : List ℕ).toFinset, 1 < crdPower n p := by
    intro p h
    by_cases small : crdPower n p < 2^50
    · obtain ⟨_, eq, pp, _⟩ := cne_plain D large cost high (mem_sdiff.mp h).1 small
      exact eq.symm ▸ pp.one_lt
    omega
  simpa using csp_sound D large cost high shape ht fuel
    (xs:=[]) (v:=0) (by simp) (by simp) (by simp) first

#print axioms csp_sound
#print axioms csp_live

end FiveSeedForest
